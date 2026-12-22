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

-- | Free traced monoidal syntax and its normal form, 'Knot'.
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
-- The module is named for 'Knot', the one-knot normal form of a free traced
-- term. The structural ladder these instances spend, and its concrete
-- instances for @(->)@ and @K m@, live in "Circuit.Trace".
--
-- Higher-level signatures (parallel composition, braid, copy\/discard,
-- shared-medium fusion, mediators) live in "Circuit.Net", "Circuit.Bimonoid",
-- and "Circuit.Shared".
module Circuit.Knot
  ( -- * Free traced category
    FreeTrace,

    -- * Trace signature
    SigTrace (..),

    -- * One-knot normal form
    Knot (..),

    -- * Fused superposition
    superpose,

    -- * Examples
    -- $examples
  )
where

import Circuit.Category (Category (..), (.>))
import Circuit.Syntax (Algebra (..), Layer (..), SigCompose (..), Syntax (..), eval, evalInto, (:+:) (..))
import Circuit.Tensor (ConstInject (..), SemiTensor (..), Symmetric (..), Tensor, Unital (..))
import Circuit.Trace (Assoc (..), OuterSwap (..), Strength (..), Trace (..))
import Circuit.Trace qualified as Ch
import Data.Bifunctor (Bifunctor (..))
import Data.Kind (Type)
import Prelude hiding (id, (.))

-- $setup
-- >>> :set -XLambdaCase
-- >>> import Circuit.Syntax (Syntax (Lift, Oper), eval, (:+:)(..))
-- >>> import Circuit.Category ((.>), K (..), runK)
-- >>> import Circuit.Syntax (run)
-- >>> import Circuit.Trace (Strength (..), Trace (..), trace)
-- >>> import Data.Functor.Identity (Identity)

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
-- (see the 'Trace' law note in "Circuit.Trace").
--
-- Interpreting a @Knot@ folds it into any base arrow with 'Trace', via
-- the 'Layer' instance: for the cartesian tensor this is the lazy knot,
-- and for the cocartesian tensor it is iteration (see the 'Trace'
-- instances in "Circuit.Trace").
data Knot (t :: Type -> Type -> Type) arr a b where
  -- | A plain base arrow.
  Arr :: arr a b -> Knot t arr a b
  -- | Tie a feedback loop. The tensor @t@ carries the hidden channel @s@.
  -- The diagonal channel of a fused 'Circuit.Channel.Step' body is hidden
  -- here by the axioma app's local conversion; an outside runner cannot seed
  -- or observe that existentially hidden channel directly.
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

-- | Lift 'Unital' through 'FreeTrace'.
instance (Unital t arr) => Unital t (FreeTrace t' arr) where
  unitl = Lift unitl
  unitl' = Lift unitl'
  unitr = Lift unitr
  unitr' = Lift unitr'

-- | Lift 'ConstInject' through 'FreeTrace'.
instance (ConstInject arr) => ConstInject (FreeTrace t' arr) where
  constIn = Lift constIn
  {-# INLINE constIn #-}

-- | Lift 'SemiTensor' through 'FreeTrace'.
--
-- This is the single lawful instance: it evaluates each 'FreeTrace' branch
-- independently with 'Circuit.Syntax.eval' and combines the results using the
-- base arrow's tensor. It is correct and black-hole-free, but does not fuse
-- feedback loops. For the fused superposition of two 'Circuit.Trace.trace's,
-- use 'superpose'.
--
-- The 'Assoc' constraint propagates: 'SemiTensor' inherits associativity,
-- and at 'FreeTrace' it reaches the base arrow's associator whenever the
-- feedback tensor matches (@t ~ t'@, per the 'Assoc' lift in
-- "Circuit.Knot").
instance
  (SemiTensor t arr, Trace t' arr, Assoc t (FreeTrace t' arr)) =>
  SemiTensor t (FreeTrace t' arr)
  where
  tensor f g = Lift (tensor (eval f) (eval g))

-- | 'Tensor' through 'FreeTrace' is the conjunction instance: the 'Unital'
-- lift above together with this 'SemiTensor' lift.
instance
  (Tensor t arr, Trace t' arr, Assoc t (FreeTrace t' arr)) =>
  Tensor t (FreeTrace t' arr)

instance
  (Symmetric t arr, Trace t' arr, Assoc t (FreeTrace t' arr)) =>
  Symmetric t (FreeTrace t' arr)
  where
  braid = Lift braid

-- | Fused parallel composition for 'FreeTrace' when the feedback tensor matches.
--
-- Two 'Circuit.Trace.trace's in parallel superpose into one
-- 'Circuit.Trace.trace' over a paired channel,
-- satisfying the superposing axiom of traced monoidal categories:
--
-- @superpose (trace f) (trace g) = trace (pre . tensor f g . post)@
--
-- where @pre@ and @post@ rearrange the paired channel via associators
-- and braiding.
--
-- Both inputs are normalised through the @Knot@ existential normal form
-- ('evalInto' 'Arr') before the match, so fusion does not depend on the input
-- being a literal top-level 'trace': a loop with a lifted arrow in front,
-- @trace f . Lift g@, is one @Knot@ after normalisation and fuses like any
-- other loop.  The result is again a single trace over one lifted base
-- arrow.  There is no silent fallback to independent evaluation — every
-- input shape takes the sharing-preserving path, and the 'Tensor'
-- instance for 'FreeTrace' remains the lawful independent-evaluation form.
--
-- Shared-medium fusion (@Circuit.Shared.sharedBy@) is the other side of the
-- contrast: one channel for both loops, with a schedule choosing the
-- interleaving.  Its @Both@ bias is observable exactly when the two bodies do
-- not commute on that channel — the centrality side condition the 'Trace'
-- class already carries.
--
-- >>> let k1 = trace (Lift (\(ns, _) -> (1 : ns, take 3 ns))) :: FreeTrace (,) (->) [Int] [Int]
-- >>> let k2 = trace (Lift (\(ns, _) -> (2 : ns, take 3 ns)))
-- >>> eval (superpose k1 k2) ([], [])
-- ([1,1,1],[2,2,2])
--
-- The same fusion works for @K@, preserving sharing across the
-- recursive channels under @MonadFix@.
--
-- >>> let k1 = trace (Lift (K $ \(ns, _) -> pure (1 : ns, take 3 ns))) :: FreeTrace (,) (K Identity) [Int] [Int]
-- >>> let k2 = trace (Lift (K $ \(ns, _) -> pure (2 : ns, take 3 ns)))
-- >>> runK (eval (superpose k1 k2)) ([], [])
-- Identity ([1,1,1],[2,2,2])
--
-- A composed input still fuses — normalisation, not surface shape, decides:
--
-- >>> let composed = Lift (+ 100) .> trace (Lift (\(ns, x) -> (1 : ns, take 3 ns ++ [x]))) :: FreeTrace (,) (->) Int [Int]
-- >>> case superpose composed (Lift (* 2)) of { Oper (R (SigTrace _)) -> "fused"; _ -> "fallback" }
-- "fused"
superpose ::
  forall t arr a b c d.
  (Tensor t arr, Trace t arr) =>
  FreeTrace t arr a b ->
  FreeTrace t arr c d ->
  FreeTrace t arr (t a c) (t b d)
superpose x y =
  case (toKnot x, toKnot y) of
    (Arr f, Arr g) ->
      Lift (tensor f g)
    (Knot f, Arr g) ->
      trace (Lift (reassoc' .> tensor f g .> reassoc))
    (Arr f, Knot g) ->
      trace (Lift (shuffle .> tensor f g .> shuffle))
    (Knot f, Knot g) ->
      trace (Lift (pre .> tensor f g .> post))
  where
    toKnot :: FreeTrace t arr u v -> Knot t arr u v
    toKnot = evalInto Arr

    reassoc :: forall x y z. arr (t (t x y) z) (t x (t y z))
    reassoc = Ch.assoc

    reassoc' :: forall x y z. arr (t x (t y z)) (t (t x y) z)
    reassoc' = Ch.assoc'

    shuffle :: forall x y z. arr (t x (t y z)) (t y (t x z))
    shuffle = Ch.outerSwap

    pre, post :: forall u v w x. arr (t (t u v) (t w x)) (t (t u w) (t v x))
    pre = reassoc .> strength shuffle .> reassoc'
    post = reassoc .> strength shuffle .> reassoc'
