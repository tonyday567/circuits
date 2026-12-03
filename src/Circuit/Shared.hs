{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

-- | Shared-medium fusion: two bodies interleaved on one shared channel.
--
-- The connective here is the multiplicative disjunction @⅋@ in operational
-- form: two sub-loops share a single channel, and a 'Schedule' resolves the
-- interleaving.  This is the mixed-mode counterpart to
-- 'Circuit.Tensor.superpose', which keeps channels independent
-- (the @⊗@ product).
--
-- 'Bias' lives in "Circuit.Tensor"; import it from there if you need the
-- schedule bias constructors.
module Circuit.Shared
  ( -- * Schedule decision
    Pick (..),

    -- * Schedule driver
    Schedule (..),

    -- * Shared fusion class
    Shared (..),

    -- * Receipt transcripts
    transcriptSharedBy,

    -- * Receipt tokens
    Stamped (..),

    -- * Shared-medium fusion signature
    SigShared (..),

    -- * Free traced category with shared-medium fusion
    SharedTrace,
  )
where

import Circuit.Category (K (..))
import Circuit.Syntax
  ( Algebra (..),
    SigCompose,
    Syntax,
    (:+:),
  )
import Circuit.Tensor (Bias (..), Tensor)
import Circuit.Trace (SigTrace)
import Data.Bifunctor (Bifunctor (..))
import Data.Kind (Type)
import Data.These (These (..))
import Prelude hiding (id, (.))

-- $setup
-- >>> import Circuit.Shared

-- | A schedule decision: which poles advance on a shared channel.
--
-- * @PickL@ — advance the left body only; the right input is not consumed
--   (corresponds to 'This').
-- * @PickR@ — advance the right body only; the left input is not consumed
--   (corresponds to 'That').
-- * @Both b@ — advance both bodies, with the bias choosing the order
--   (corresponds to 'These').
data Pick = PickL | PickR | Both Bias
  deriving (Eq, Show)

-- | A schedule drives shared-medium fusion.
--
-- The state @s@ is threaded through the fusion; in typical use it is the
-- shared channel.  At each step the schedule looks at the state and chooses
-- which poles advance, returning the updated schedule state.
newtype Schedule s = Schedule
  { -- | Given the current shared state, return the updated state and a 'Pick'
    -- value describing which poles advance and in what order.
    chooseS :: s -> (s, Pick)
  }

-- | Tensors that support shared-medium fusion of two knot bodies.
--
-- This is the operational content of the multiplicative disjunction: two
-- sub-loops share one channel, and a 'Schedule' resolves the interleaving.
-- Contrast 'Circuit.Tensor.superpose', which keeps the channels independent (⊗).
class (Tensor t arr) => Shared t arr where
  -- | Fuse two knot bodies over a shared channel.
  --
  -- The combined body has type @arr (t s (t a c)) (t s (These b d))@: one
  -- shared state @s@, paired inputs @a@ and @c@, and a partial output.  At
  -- each step the schedule chooses which body advances; the gated body's
  -- input is discarded and no output is produced for that side.
  sharedBy ::
    Schedule s ->
    arr (t s a) (t s b) ->
    arr (t s c) (t s d) ->
    arr (t s (t a c)) (t s (These b d))

-- | Cartesian shared fusion on functions.
--
-- The schedule chooses which bodies advance and in what order.  @PickL@/@PickR@
-- run only the chosen body and emit a partial 'This'/'That' product; the
-- other body's input is discarded.  @Both LeftFirst@ / @Both RightFirst@ run
-- both bodies, threading the shared state in the chosen order, and emit a
-- total 'These' product.  The two orders are observationally different
-- exactly when the bodies do not commute on the shared channel — premonoidal
-- non-centrality, witnessed in @Axioma.Shared@: two commuting adders are
-- order-invisible even though both read and write @s@.
instance Shared (,) (->) where
  sharedBy sched f g (s, (a, c)) =
    let (s', pick) = chooseS sched s
     in case pick of
          PickL ->
            let (s'', b) = f (s', a)
             in (s'', This b)
          PickR ->
            let (s'', d) = g (s', c)
             in (s'', That d)
          Both LeftFirst ->
            let (s'', b) = f (s', a)
                (s''', d) = g (s'', c)
             in (s''', These b d)
          Both RightFirst ->
            let (s'', d) = g (s', c)
                (s''', b) = f (s'', a)
             in (s''', These b d)
  {-# INLINE sharedBy #-}

-- | Cartesian shared fusion on @K@ arrows.
instance (Monad m) => Shared (,) (K m) where
  sharedBy sched (K f) (K g) =
    K $ \(s, (a, c)) -> do
      let (s', pick) = chooseS sched s
      case pick of
        PickL -> do
          (s'', b) <- f (s', a)
          pure (s'', This b)
        PickR -> do
          (s'', d) <- g (s', c)
          pure (s'', That d)
        Both LeftFirst -> do
          (s'', b) <- f (s', a)
          (s''', d) <- g (s'', c)
          pure (s''', These b d)
        Both RightFirst -> do
          (s'', d) <- g (s', c)
          (s''', b) <- f (s'', a)
          pure (s''', These b d)
  {-# INLINE sharedBy #-}

-- | Occurrence-tokens for values.
--
-- A 'Stamped' value pairs an occurrence token (a /stamp/) with a payload.
-- The stamp is an observation receipt: an id, a timestamp, a line number,
-- or any other token that names the occurrence without changing the
-- payload's meaning.
--
-- === Free theorem
--
-- The stamp is untouched by payload mapping:
--
-- @
-- receipt (fmap f s) = receipt s
-- stamped (fmap f s) = f (stamped s)
-- @
--
-- >>> let s = Stamped 42 "hello"
-- >>> receipt (fmap reverse s)
-- 42
-- >>> stamped (fmap reverse s)
-- "olleh"
data Stamped r a = Stamped
  { -- | Occurrence token / receipt.  Not touched by 'fmap'.
    receipt :: r,
    -- | The labelled payload.
    stamped :: a
  }
  deriving (Eq, Show, Functor, Foldable, Traversable)

instance Bifunctor Stamped where
  bimap f g (Stamped r a) = Stamped (f r) (g a)

-- | Run two bodies under a schedule, collecting a receipt transcript.
--
-- Each tick is stamped with the pick the schedule made at the pre-step
-- state — the decision that caused this fusion step.  The payload is the
-- fusion's partial output, provenance-tagged by 'These'.  A scheduled
-- run's honest transcript is receipt-shaped throughout: the marks are the
-- schedule's picks, the payloads are the bodies' outputs.
transcriptSharedBy ::
  Schedule s ->
  ((s, a) -> (s, b)) ->
  ((s, c) -> (s, d)) ->
  s ->
  [(a, c)] ->
  [Stamped Pick (These b d)]
transcriptSharedBy sched f g s0 = go s0
  where
    go _ [] = []
    go s (x : xs) =
      let pick = snd (chooseS sched s)
          (s', out) = sharedBy sched f g (s, x)
       in Stamped pick out : go s' xs

-- Shared-medium fusion signature

-- | Shared-medium fusion (the tensor product ⅋), parameterised by a schedule.
--
-- The constructor takes two bodies that already share a feedback type @s@ and
-- produces the untraced shared body.  The surrounding 'SigTrace' closes the
-- feedback loop over @s@, yielding a morphism @t a c -> These b d@.
data SigShared (t :: Type -> Type -> Type) arr rec i o where
  SigShared ::
    Schedule s ->
    rec (t s a) (t s b) ->
    rec (t s c) (t s d) ->
    SigShared t arr rec (t s (t a c)) (t s (These b d))

instance (Shared t arr') => Algebra (SigShared t) arr arr' where
  type Ctx (SigShared t) arr arr' = Shared t arr'
  alg _ rec (SigShared sched f g) = sharedBy sched (rec f) (rec g)

-- | Free traced category with shared-medium fusion (the ⅋ connective).
type SharedTrace t arr = Syntax (SigCompose :+: SigShared t :+: SigTrace t) arr
