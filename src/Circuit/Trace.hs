{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Free traced monoidal category syntax.
--
-- This module packages the traced-monoidal layer on top of the generic
-- free-construction substrate in "Circuit.Syntax". The signature sum is
--
-- @
-- @SigCompose@ ':+:' @SigTrace@ t
-- @
--
-- where @SigCompose@ provides sequential composition and @SigTrace@ provides
-- feedback / trace over the channel tensor @t@.
--
-- Higher-level signatures (parallel composition, braid, copy\/discard,
-- shared-medium fusion, mediators) live in "Circuit.Net", "Circuit.Bimonoid",
-- and "Circuit.Shared".
module Circuit.Trace
  ( -- * Free traced category
    FreeTrace,

    -- * Trace signature
    SigTrace (..),

    -- * One-knot normal form
    Knot (..),

    -- * Examples
    -- $examples
  )
where

import Circuit.Category (Category (..), (.>))
import Circuit.Syntax (Algebra (..), Layer (..), SigCompose (..), Syntax (..), evalInto, (:+:) (..))
import Circuit.Traced (Assoc (..), OuterSwap (..), Strength (..), Trace (..))
import Data.Bifunctor (Bifunctor (..))
import Data.Kind (Type)
import Prelude hiding (id, (.))

-- $setup
-- >>> import Circuit.Syntax (Syntax (Lift), eval)
-- >>> import Circuit.Category ((.>))
-- >>> import Circuit.Syntax (run)
-- >>> import Circuit.Traced (Strength (..), Trace (..))

-- Trace signature

-- | Feedback loop / trace over tensor @t@.
--
-- The type and its constructor are both @SigTrace@, matching every other
-- @Sig*@ family; the constructor wraps the loop body.
data SigTrace (t :: Type -> Type -> Type) arr rec a b where
  SigTrace ::
    rec (t s a) (t s b) ->
    SigTrace t arr rec a b

instance (Trace t arr') => Algebra (SigTrace t) arr arr' where
  type Ctx (SigTrace t) arr arr' = Trace t arr'
  alg ::
    forall (rec :: Type -> Type -> Type) (b :: Type) (c :: Type).
    (forall x y. arr x y -> arr' x y) ->
    (forall x y. rec x y -> arr' x y) ->
    SigTrace t arr rec b c ->
    arr' b c
  alg _ rec (SigTrace @_ @_ @_ @_ @_ @_ f) = trace (rec f)

-- Free traced monoidal category over tensor @t@

-- | Free traced monoidal category over tensor @t@.
type FreeTrace t arr = Syntax (SigCompose :+: SigTrace t) arr

-- | 'FreeTrace' is a 'Layer': the target must carry 'Trace' in @t@, no
-- extra source constraints are needed, and 'bind' is 'evalInto'.
--
-- The @bind unit = id@ law holds only up to structural unfolding: the fold
-- interprets a @SigTrace@ node with the target's 'trace' rather than
-- preserving the syntax node.
instance Layer (Syntax (SigCompose :+: SigTrace t)) where
  type Law (Syntax (SigCompose :+: SigTrace t)) arr' = Trace t arr'
  type Bind (Syntax (SigCompose :+: SigTrace t)) arr = ()
  unit = Lift
  bind = evalInto

-- Instances for the free traced category

instance (Category arr) => Category (FreeTrace t arr) where
  id = Lift id
  f . g = Oper (L (SigCompose f g))

instance (Category arr, Assoc t arr) => Assoc t (FreeTrace t arr) where
  assoc = Lift assoc
  assoc' = Lift assoc'

instance (Category arr, OuterSwap t arr) => OuterSwap t (FreeTrace t arr) where
  outerSwap = Lift outerSwap

-- | Tensorial strength for the free traced category, structurally.
--
-- The operation is pushed inside the syntax rather than evaluated:
--
-- * a lifted base arrow is strengthened at the base;
-- * a composition strengthens both halves;
-- * a traced body is slid so the scaffolding sits outside the loop,
--   strengthened, and traced — the free form of the traced-category strength
--   axiom (an independent payload wire is invisible to the trace).
--
-- Nothing here evaluates, so the base category is never asked to be traced:
-- the free traced category really is free over an untraced base.
--
-- The structural fold agrees with evaluating first and strengthening at the
-- base (a mutation of the outerSwap placement would swap loop wire and payload,
-- changing the answer):
--
-- >>> let f = (\(s, x) -> (x, s + x)) :: (Int, Int) -> (Int, Int)
-- >>> let t = trace (Lift f) :: FreeTrace (,) (->) Int Int
-- >>> eval (strength t) (7, 3)
-- (7,6)
-- >>> strength (eval t) (7, 3)
-- (7,6)
instance (Category arr, OuterSwap t arr, Strength t arr) => Strength t (FreeTrace t arr) where
  strength (Lift f) = Lift (strength f)
  strength (Oper (L (SigCompose g f))) = strength g . strength f
  strength (Oper (R (SigTrace body))) = trace (Lift outerSwap .> strength body .> Lift outerSwap)

-- | Trace for the free traced category: a constructor, not an evaluation.
--
-- The constraints are exactly what the superclass ('Strength') needs
-- structurally; the base category is not required to be traced.
instance (Category arr, OuterSwap t arr, Strength t arr) => Trace t (Syntax (SigCompose :+: SigTrace t) arr) where
  trace body = Oper (R (SigTrace body))

-- * One-knot normal form

-- | The free traced monoidal category over tensor @t@, in existential
-- normal form.
--
-- Two constructors:
--
--   * 'Arr' — a plain base arrow.
--   * @Knot@ — a feedback loop with hidden channel @s@.
--
-- The 'Category' instance performs the traced-monoidal laws at
-- composition time: composing a @Knot@ with a @Knot@ reassociates the
-- pair of channels, swaps one channel past the other body and back, and
-- rejoins — vanishing (b) as a term rewrite.  Every value is therefore
-- already in normal form: at most one @Knot@ at the top, over a
-- base-arrow body.  The rewrite spends the base's 'Assoc', 'OuterSwap',
-- and 'Strength' structure once per fusion.
--
-- Over a premonoidal base the rewrite is sound only when the structural
-- maps are central — the Benton–Hyland Central Sliding side condition
-- (see the 'Trace' law note in "Circuit.Traced").
--
-- Interpreting a @Knot@ folds it into any base arrow with 'Trace', via
-- the 'Layer' instance: for the cartesian tensor this is the lazy knot,
-- and for the cocartesian tensor it is iteration (see the 'Trace'
-- instances in "Circuit.Traced").
data Knot (t :: Type -> Type -> Type) arr a b where
  -- | A plain base arrow.
  Arr :: arr a b -> Knot t arr a b
  -- | Tie a feedback loop. The tensor @t@ carries the hidden channel @s@.
  -- The diagonal channel of a fused 'Circuit.Channel.Step' body is hidden
  -- here by 'Circuit.Channel.stepAsKnot'; an outside runner cannot seed or
  -- observe that existentially hidden channel directly.
  Knot :: arr (t s a) (t s b) -> Knot t arr a b

-- $examples
--
-- >>> run (Arr (+1) :: Knot (,) (->) Int Int) 5
-- 6
--
-- >>> run (Knot (\(acc, x) -> (x, acc)) :: Knot (,) (->) Int Int) 42
-- 42
--
-- For the @(,)@ tensor the channel value is self-referential, so the body
-- must not force the channel before producing its constructor:
--
-- >>> run (Knot (\ ~(ns, ()) -> (0 : ns, take 3 ns)) :: Knot (,) (->) () [Int]) ()
-- [0,0,0]
--
-- The cocartesian tensor iterates: 'Left' feeds back, 'Right' exits.
--
-- >>> let cd = either (\n -> if n > 0 then Left (n - 1) else Right n) (\n -> if n > 0 then Left (n - 1) else Right n)
-- >>> run (Knot cd :: Knot Either (->) Int Int) 5
-- 0
--
-- Composition keeps the normal form: two knots fuse into one.
--
-- >>> let fused = Knot (\(s, x) -> (s + x, s)) .> Knot (\(s, x) -> (s * x, s)) :: Knot (,) (->) Int Int
-- >>> case fused of { Knot _ -> "one knot"; Arr _ -> "plain" }
-- "one knot"

-- | Composition in existential normal form.
--
-- @Knot@ fused with @Knot@ is a single @Knot@ over the paired channel:
-- the composite body reassociates rightward, runs @g@ under the outer
-- channel, swaps @f@'s channel out and back, and reassociates leftward.
instance (Strength t arr) => Category (Knot t arr) where
  id = Arr id
  Arr f . Arr g = Arr (f . g)
  Knot f . Arr g = Knot (strength g .> f)
  Arr f . Knot g = Knot (g .> strength f)
  Knot f . Knot g = Knot (assoc .> strength g .> outerSwap .> strength f .> outerSwap .> assoc')

-- | Lift the base associator through @Knot@.
instance (Strength t arr) => Assoc t (Knot t arr) where
  assoc = Arr assoc
  assoc' = Arr assoc'

-- | Lift the base outerSwap through @Knot@.
instance (Strength t arr) => OuterSwap t (Knot t arr) where
  outerSwap = Arr outerSwap

-- | Lift 'Strength' through @Knot@.
--
-- A traced body is slid so the new outer channel passes outside the
-- loop, strengthened, and slid back.
instance (Strength t arr) => Strength t (Knot t arr) where
  strength (Arr f) = Arr (strength f)
  strength (Knot f) = Knot (outerSwap .> strength f .> outerSwap)

-- | Lift 'Trace' through @Knot@.
--
-- 'trace' wraps a body as a @Knot@; tracing a @Knot@ reassociates its two
-- channels into one — vanishing (b) again. The context needs only
-- 'Strength' in the base arrow: no base 'Trace' is called, because the
-- result stays a single @Knot@.
instance (Strength t arr) => Trace t (Knot t arr) where
  trace (Arr f) = Knot f
  trace (Knot f) = Knot (assoc .> f .> assoc')

-- | Postcomposition with a pure payload morphism.
instance (Bifunctor t) => Functor (Knot t (->) a) where
  fmap f (Arr g) = Arr (g .> f)
  fmap f (Knot g) = Knot (g .> second f)

-- | @Knot@ is a free layer over a 'Trace'-able base: 'unit' embeds a base
-- arrow as 'Arr', and 'bind' folds a @Knot@ by tracing the mapped body.
instance Layer (Knot t) where
  type Law (Knot t) arr' = Trace t arr'

  type Bind (Knot t) arr = ()

  unit = Arr

  bind ::
    (Law (Knot t) arr') =>
    (forall x y. arr x y -> arr' x y) ->
    Knot t arr a b ->
    arr' a b
  bind h (Arr f) = h f
  bind h (Knot f) = trace (h f)
