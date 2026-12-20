{-# LANGUAGE CPP #-}
{-# LANGUAGE TupleSections #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Linear cotangent maps — the base arrow for reverse-mode gradients.
--
-- @Pullback b a@ is a linear map @b -> a@ read as an arrow from @b@
-- (output cotangent) to @a@ (input cotangent).  Composition is plain
-- function composition — the /reversal/ is not in this category, it is
-- in how a net is transposed so that output cotangents flow back to input
-- cotangents.  Within an arrow the chain rule is then just @(.)@.
--
-- This is the linear semantics behind reverse-mode automatic
-- differentiation: a 'Net' whose wires carry pullbacks rather than smooth
-- maps, avoiding the second-derivative confusion that comes from trying to
-- compose Diff arrows directly.
module Circuit.Pullback
  ( -- * Linear cotangent arrow
    Pullback (..),

    -- * Running a pullback net
    evalPullback,
  )
where

import Circuit.Bimonoid (CopyT (..), DiscardT (..), Merge, MergeT (..), Zero, ZeroT (..), merge, zero)
import Circuit.Category (Category (..))
import Circuit.Net (Net)
import Circuit.Syntax (run)
import Circuit.Tensor (SemiTensor (..), Symmetric (..), Tensor, Unital (..))
import Circuit.Traced (Assoc (..), OuterSwap (..), Strength (..), Trace (..))
import Data.Bifunctor
import Prelude hiding (id, (.))

-- $setup
-- >>> import Circuit.Category (Category (..), (.>))
-- >>> import Circuit.Bimonoid (Copy, Discard, Merge, Zero, copy, discard, merge, zero)
-- >>> import Circuit.Traced (Assoc (..), OuterSwap (..), Strength (..), Trace (..))
-- >>> import Circuit.Tensor (Symmetric (..), SemiTensor (..), Tensor, Unital (..))
-- >>> import Circuit.Net (Net)
-- >>> import Circuit.Syntax (Syntax (Lift))
-- >>> import Prelude hiding (id, (.))

-- | A linear map from output cotangents to input cotangents, read as
-- an arrow @b -> a@.
--
-- >>> let pb = Pullback (*2) :: Pullback Double Double
-- >>> runPullback pb 3
-- 6.0
newtype Pullback b a = Pullback
  { -- | Apply the pullback to an output cotangent.
    runPullback :: b -> a
  }

instance Category Pullback where
  id = Pullback id
  Pullback g . Pullback f = Pullback (\x -> g (f x))
  {-# INLINE id #-}
  {-# INLINE (.) #-}

-- | Parallel composition pairs pullbacks independently; 'braid' swaps
-- the two cotangents.
--
-- >>> let f = Pullback (+1) :: Pullback Int Int
-- >>> let g = Pullback (*2) :: Pullback Int Int
-- >>> runPullback (tensor f g) (3, 4)
-- (4,8)
instance Unital (,) Pullback where
  unitl = Pullback snd
  {-# INLINE unitl #-}
  unitl' = Pullback ((),)
  {-# INLINE unitl' #-}
  unitr = Pullback fst
  {-# INLINE unitr #-}
  unitr' = Pullback (,())
  {-# INLINE unitr' #-}

instance SemiTensor (,) Pullback where
  tensor (Pullback f) (Pullback g) = Pullback (Data.Bifunctor.bimap f g)
  {-# INLINE tensor #-}

-- | 'Tensor' for 'Pullback' is the conjunction: 'Unital' plus this
-- 'SemiTensor'.
instance Tensor (,) Pullback

instance Symmetric (,) Pullback where
  braid = Pullback (\(b, a) -> (a, b))
  {-# INLINE braid #-}

instance Strength (,) Pullback where
  strength (Pullback f) = Pullback (\(a, b) -> (a, f b))
  {-# INLINE strength #-}

-- | The cartesian trace for pullbacks.
--
-- The body is a linear map @f :: (x, c) -> (x, b)@.  The traced
-- pullback @c -> b@ solves the affine feedback equation in cotangent
-- space:
--
-- > (dx, db) = f (dx, dc)
--
-- solved by the same lazy knot that a differentiable arrow uses.  For
-- strict carriers with nonzero channel self-coupling this diverges,
-- exactly as the lazy differentiable trace does.  Unlike the differentiable
-- case, though, the equation here is /always affine/ — 'Pullback' arrows are
-- linear by construction — so a knot over a star-semiring carrier can be
-- eliminated outright rather than iterated.  Both regimes are guarded by
-- the pullback topic of @circuits-axioma@ ("Axioma.Pullback").
--
-- >>> let body = Pullback (\(dx', dc) -> (2.0 * dc, dx')) :: Pullback (Double, Double) (Double, Double)
-- >>> runPullback (trace body) 1.0
-- 2.0
instance Trace (,) Pullback where
  trace (Pullback f) = Pullback $ \dc ->
    let ~(dx, db) = f (dx, dc)
     in db
  {-# INLINE trace #-}

-- | The comonoid instances are the reversed cotangents of forward 'merge'
-- and 'zero': 'Circuit.Bimonoid.copy' duplicates a cotangent, and
-- 'Circuit.Bimonoid.discard' returns the unit
-- cotangent.
--
-- These are not used by the transposition step of reverse-mode AD (which
-- encodes structural rows as @Lift@s to avoid channel-type constraints), but
-- they make 'Pullback' a full bimonoid carrier.
--
-- >>> runPullback (copy :: Pullback Int (Int, Int)) 3
-- (3,3)
-- >>> runPullback (discard :: Pullback Int ()) 5
-- ()
instance CopyT (,) Pullback a where
  copyT = Pullback (\b -> (b, b))
  {-# INLINE copyT #-}

instance DiscardT (,) Pullback a where
  discardT = Pullback (const ())
  {-# INLINE discardT #-}

-- | The monoid instances are the reversed cotangents of forward
-- 'Circuit.Bimonoid.copy' and 'Circuit.Bimonoid.discard': 'merge' combines
-- cotangents with the base 'merge', and 'zero'
-- obtains the zero cotangent from the base 'zero'.
--
-- >>> runPullback (merge :: Pullback (Int, Int) Int) (1, 2)
-- 3
-- >>> runPullback (zero :: Pullback () Int) ()
-- 0
instance (Merge (->) a) => MergeT (,) Pullback a where
  mergeT = Pullback (\(b1, b2) -> merge (b1, b2))
  {-# INLINE mergeT #-}

instance (Zero (->) a) => ZeroT (,) Pullback a where
  zeroT = Pullback (\() -> zero ())
  {-# INLINE zeroT #-}

-- | Evaluate a pullback net at a single output cotangent.
--
-- This is the one-shot reverse pass: the net was built by transposing a
-- smooth net, and applying it to a cotangent @db@ yields the input
-- cotangent @da@.
--
-- The load-bearing claim is the chain rule under feedback: the cotangent
-- of a composite is the composite of the cotangents — including through a
-- 'Trace' feedback loop, whose affine channel equation the lazy knot solves
-- when the channel self-coupling is zero and diverges on strict carriers
-- when it is not.  In the divergent case the feedback gradient is read in
-- closed form (@b ⋅ star a ⋅ c@) and composed downstream like any other
-- cotangent map.  Guarded by the pullback topic of @circuits-axioma@
-- ("Axioma.Pullback").
--
-- Composing linear pullbacks in a net is plain arrow composition:
--
-- >>> evalPullback (Lift (Pullback (* 2)) .> Lift (Pullback (* 3)) :: Net (,) Pullback Int Int) 1
-- 6
evalPullback :: Net (,) Pullback b a -> b -> a
evalPullback n = runPullback (run n)
{-# INLINE evalPullback #-}

-- | Cartesian channel plumbing for pullbacks.
instance Assoc (,) Pullback where
  assoc = Pullback (\((s, s'), x) -> (s, (s', x)))
  assoc' = Pullback (\(s, (s', x)) -> ((s, s'), x))

instance OuterSwap (,) Pullback where
  outerSwap = Pullback (\(s, (s', x)) -> (s', (s, x)))
