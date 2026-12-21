{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

-- | The bimonoid layer of circuit wiring.
--
-- 'CopyT', 'DiscardT', 'MergeT' and 'ZeroT' are the dictionaries for copying,
-- discarding, merging and introducing channel objects over a wiring tensor.
-- 'BimonoidT' bundles all four capabilities. The pair API — 'Copy', 'Discard',
-- 'Merge', 'Zero' and 'Bimonoid', with their lower-case methods — is derived
-- at @(,)@; it adds no second dictionary route. Bare names are the @(,)@
-- specialisation and @*T@ names quantify over the tensor.
--
-- Laws (instance obligations, not checked by the class): 'copyT' and
-- 'discardT' form a comonoid relative to the tensor's braiding and unitors
-- (coassociative, cocommutative where 'braid' exists, 'discardT' the counit);
-- 'mergeT' and 'zeroT' form a monoid relative to the tensor's associator and
-- unitors (commutativity is an instance property, not a class requirement);
-- compatibility of the two (copy/zero and discard/merge homomorphisms) is
-- also an instance obligation. Numeric carriers use addition and zero;
-- floating-point addition is only approximately associative.
--
-- The module also hosts the free dagger category (@Dagger@, 'dagger'): a value
-- pairs a forward arrow with a backward arrow, composition runs covariant
-- forward and contravariant backward, and 'dagger' swaps the directions. Its
-- generic bimonoid instances dualise the structural rules: forward copy is
-- backward merge, forward discard is backward zero, and vice versa.
--
-- Design note: see the copy/discard design note below.
module Circuit.Bimonoid
  ( -- * Pair API
    Copy,
    copy,
    Discard,
    discard,
    Merge,
    merge,
    Zero,
    zero,
    CopyDiscard,
    MergeZero,
    Bimonoid,

    -- * Free-syntax signatures
    SigCopy (..),
    SigDiscard (..),
    SigMerge (..),
    SigZero (..),

    -- * Tensor-generic capabilities
    CopyT (..),
    DiscardT (..),
    MergeT (..),
    ZeroT (..),
    BimonoidT,

    -- * Free dagger category
    Dagger (..),
    dagger,

    -- * Design note
    -- $copy-discard-design
  )
where

import Circuit.Category (Category (..), K (..))
import Circuit.Syntax (Algebra (..), (:+:) (..))
import Circuit.Tensor (SemiTensor (..), Symmetric (..), Tensor, Unit, Unital (..))
import Circuit.Traced (Assoc (..), OuterSwap (..), Strength (..), Trace (..))
import Data.Kind (Type)
import Prelude hiding (id, (.))

-- $setup
-- >>> import Circuit.Bimonoid
-- >>> import Circuit.Tensor (Symmetric (..), Tensor (..))
-- >>> import Circuit.Category (Category (..), (.>))
-- >>> import Prelude hiding (id, (.))

-- * Merge / Zero: monoid structure on channel objects

-- | Combine two values under the wiring tensor.
--
-- The row dictionaries use the tensor's object former and unit, but do not
-- require a 'Tensor' instance. This preserves arrows such as @FinRel@ whose
-- categorical combinators carry explicit object-dimension evidence.
class MergeT t arr a where
  mergeT :: arr (t a a) a

-- | The neutral element under the wiring tensor.
class ZeroT t arr a where
  zeroT :: arr (Unit t) a

-- | The pair specialisation of 'MergeT'.
type Merge arr a = MergeT (,) arr a

-- | Combine a pair of values. This is 'mergeT' at @(,)@.
merge :: (Merge arr a) => arr (a, a) a
merge = mergeT @(,)
{-# INLINE merge #-}

-- | The pair specialisation of 'ZeroT'.
type Zero arr a = ZeroT (,) arr a

-- | Introduce the neutral value. This is 'zeroT' at @(,)@.
zero :: (Zero arr a) => arr () a
zero = zeroT @(,)
{-# INLINE zero #-}

-- | The bundled pair monoid.
type MergeZero arr a = (Merge arr a, Zero arr a)

-- | The unit type carries the trivial monoid.
--
-- >>> merge ((), ()) :: ()
-- ()
-- >>> zero () :: ()
-- ()
instance MergeT (,) (->) () where
  mergeT _ = ()
  {-# INLINE mergeT #-}

instance ZeroT (,) (->) () where
  zeroT _ = ()
  {-# INLINE zeroT #-}

-- | Numeric carriers.  'merge' is addition, 'zero' is 0.
--
-- >>> merge (1, 2) :: Int
-- 3
-- >>> zero () :: Int
-- 0
-- >>> merge (1.0, 2.0) :: Double
-- 3.0
-- >>> zero () :: Double
-- 0.0
instance MergeT (,) (->) Int where
  mergeT = uncurry (+)
  {-# INLINE mergeT #-}

instance ZeroT (,) (->) Int where
  zeroT _ = 0
  {-# INLINE zeroT #-}

instance MergeT (,) (->) Integer where
  mergeT = uncurry (+)
  {-# INLINE mergeT #-}

instance ZeroT (,) (->) Integer where
  zeroT _ = 0
  {-# INLINE zeroT #-}

instance MergeT (,) (->) Double where
  mergeT = uncurry (+)
  {-# INLINE mergeT #-}

instance ZeroT (,) (->) Double where
  zeroT _ = 0
  {-# INLINE zeroT #-}

instance MergeT (,) (->) Float where
  mergeT = uncurry (+)
  {-# INLINE mergeT #-}

instance ZeroT (,) (->) Float where
  zeroT _ = 0
  {-# INLINE zeroT #-}

-- | Boolean monoid under disjunction.
--
-- Idempotent because @True || True = True@.
--
-- >>> merge (True, False) :: Bool
-- True
-- >>> zero () :: Bool
-- False
instance MergeT (,) (->) Bool where
  mergeT = uncurry (||)
  {-# INLINE mergeT #-}

instance ZeroT (,) (->) Bool where
  zeroT _ = False
  {-# INLINE zeroT #-}

-- | Componentwise 'merge' on pairs.
--
-- >>> merge ((3, 4), (5, 6)) :: (Int, Int)
-- (8,10)
instance (Merge (->) a, Merge (->) b) => MergeT (,) (->) (a, b) where
  mergeT ((a, b), (a', b')) = (merge (a, a'), merge (b, b'))
  {-# INLINE mergeT #-}

instance (Zero (->) a, Zero (->) b) => ZeroT (,) (->) (a, b) where
  zeroT u = (zero u, zero u)
  {-# INLINE zeroT #-}

-- | Lists via elementwise 'merge', padded with 'zero'.
--
-- For lists of unequal length, the shorter list is implicitly extended
-- with the element 'zero'. The unit is the empty list.
--
-- >>> merge ([1, 2], [3, 4, 5]) :: [Int]
-- [4,6,5]
-- >>> merge ([], [3, 4, 5]) :: [Int]
-- [3,4,5]
instance (Merge (->) a, Zero (->) a) => MergeT (,) (->) [a] where
  mergeT (xs, ys) = go xs ys
    where
      go [] [] = []
      go [] (y : ys') = merge (zero (), y) : go [] ys'
      go (x : xs') [] = merge (x, zero ()) : go xs' []
      go (x : xs') (y : ys') = merge (x, y) : go xs' ys'
  {-# INLINE mergeT #-}

instance ZeroT (,) (->) [a] where
  zeroT _ = []
  {-# INLINE zeroT #-}

-- * Copy / Discard: comonoid structure on channel objects

-- | Copy a value into the tensor product with itself.
class CopyT t arr a where
  copyT :: arr a (t a a)

-- | Discard a value to the tensor unit.
class DiscardT t arr a where
  discardT :: arr a (Unit t)

-- | All four structural capabilities over one wiring tensor.
--
-- This is a constraint synonym implemented as an empty class with a blanket
-- instance: one quantified constraint can carry all four dictionaries. It
-- imposes no law and no compatibility check; see the module header for the
-- laws instances are expected to obey. GHC also accepts four separate
-- quantified constraints, and universal-only quantification remains limited
-- to base arrows with instances for every object.
class (CopyT t arr a, DiscardT t arr a, MergeT t arr a, ZeroT t arr a) => BimonoidT t arr a

instance (CopyT t arr a, DiscardT t arr a, MergeT t arr a, ZeroT t arr a) => BimonoidT t arr a

-- | The pair specialisation of 'CopyT'.
type Copy arr a = CopyT (,) arr a

-- | Copy a value into a pair. This is 'copyT' at @(,)@.
--
-- Laws:
--
-- @
--   fst . copy = id              -- left unit
--   snd . copy = id              -- right unit
--   (copy × id) . copy = (id × copy) . copy  -- coassociativity
--   braid . copy = copy          -- cocommutativity
-- @
copy :: (Copy arr a) => arr a (a, a)
copy = copyT @(,)
{-# INLINE copy #-}

-- | The pair specialisation of 'DiscardT'.
type Discard arr a = DiscardT (,) arr a

-- | Discard a value. This is 'discardT' at @(,)@.
discard :: (Discard arr a) => arr a ()
discard = discardT @(,)
{-# INLINE discard #-}

-- | The bundled pair comonoid.
type CopyDiscard arr a = (Copy arr a, Discard arr a)

-- | The pair specialisation of 'BimonoidT'.
type Bimonoid arr a = BimonoidT (,) arr a

-- * Free dagger category

-- The free dagger category itself — pairing a forward arrow with a backward
-- arrow and swapping them with 'dagger' — and the bimonoid interlock
-- instances that dualise the structural rules.

-- | The free dagger category over a base arrow.
--
-- @Dagger arr a b@ is a pair of arrows @arr a b@ (forward) and
-- @arr b a@ (backward).  Composition is covariant forward, contravariant
-- backward: @Dagger f g . Dagger f' g' = Dagger (f . f') (g' . g)@.
--
-- >>> let d = Dagger (+1) (subtract 1) :: Dagger (->) Int Int
-- >>> front d 5
-- 6
-- >>> back d 6
-- 5
data Dagger arr a b = Dagger
  { -- | The forward direction.
    front :: arr a b,
    -- | The backward direction.
    back :: arr b a
  }

-- | The dagger operation: braid forward and backward.
--
-- Involutive: @dagger . dagger = id@.
dagger :: Dagger arr a b -> Dagger arr b a
dagger (Dagger f g) = Dagger g f

instance (Category arr) => Category (Dagger arr) where
  id = Dagger id id
  {-# INLINE id #-}

  Dagger f g . Dagger f' g' = Dagger (f . f') (g' . g)
  {-# INLINE (.) #-}

instance (Strength t arr) => Strength t (Dagger arr) where
  strength (Dagger f g) = Dagger (strength f) (strength g)
  {-# INLINE strength #-}

instance (Trace t arr) => Trace t (Dagger arr) where
  trace (Dagger f g) = Dagger (trace f) (trace g)
  {-# INLINE trace #-}

-- | Bimonoid interlock through @Dagger@.
--
-- Copy on the dagger requires merge on the base, discard requires zero, and
-- conversely. These are the only dictionaries at the pair tensor too, through
-- the derived pair API; no overlap or commitment between routes remains. The
-- interlock makes 'Circuit.Net.daggerNet' total over a generic wiring tensor.
-- @Dagger FinRel@ exposes all four dualities in the circuits-rel oracle.
--
-- >>> let d = copyT @(,) @(Dagger (->)) @Int :: Dagger (->) Int (Int, Int)
-- >>> front d 5
-- (5,5)
-- >>> back d (2, 3)
-- 5
instance (CopyT t arr a, MergeT t arr a) => CopyT t (Dagger arr) a where
  copyT = Dagger (copyT @t) (mergeT @t)
  {-# INLINE copyT #-}

instance (DiscardT t arr a, ZeroT t arr a) => DiscardT t (Dagger arr) a where
  discardT = Dagger (discardT @t) (zeroT @t)
  {-# INLINE discardT #-}

instance (MergeT t arr a, CopyT t arr a) => MergeT t (Dagger arr) a where
  mergeT = Dagger (mergeT @t) (copyT @t)
  {-# INLINE mergeT #-}

instance (ZeroT t arr a, DiscardT t arr a) => ZeroT t (Dagger arr) a where
  zeroT = Dagger (zeroT @t) (discardT @t)
  {-# INLINE zeroT #-}

instance (Unital t arr) => Unital t (Dagger arr) where
  unitl = Dagger unitl unitl'
  {-# INLINE unitl #-}
  unitl' = Dagger unitl' unitl
  {-# INLINE unitl' #-}
  unitr = Dagger unitr unitr'
  {-# INLINE unitr #-}
  unitr' = Dagger unitr' unitr
  {-# INLINE unitr' #-}

instance (SemiTensor t arr) => SemiTensor t (Dagger arr) where
  tensor (Dagger f g) (Dagger f' g') = Dagger (tensor f f') (tensor g g')
  {-# INLINE tensor #-}

-- | 'Tensor' for @Dagger@ is the conjunction: the 'Unital' dagger above
-- merge this 'SemiTensor' dagger.
instance (Tensor t arr) => Tensor t (Dagger arr)

instance (Symmetric t arr) => Symmetric t (Dagger arr) where
  braid = Dagger braid braid
  {-# INLINE braid #-}

instance (Assoc t arr) => Assoc t (Dagger arr) where
  assoc = Dagger assoc assoc'
  assoc' = Dagger assoc' assoc

instance (OuterSwap t arr) => OuterSwap t (Dagger arr) where
  outerSwap = Dagger outerSwap outerSwap

-- $copy-discard-design
--
-- The free-syntax copy and discard rows ('SigCopy', 'SigDiscard') require a
-- 'CopyT' / 'DiscardT' dictionary at construction or fold time; the
-- dictionaries below are that explicit capability for selected base types.
--
-- Two limits are worth stating plainly. First, the base arrow @(->)@ is
-- unrestricted: @Lift (\x -> (x, x))@ copies any value without a 'CopyT'
-- instance, so nothing stops silent copying at the base category. Second,
-- this is unrelated to @Circuit.Linear@'s @!A@ / 'Circuit.Linear.Bang',
-- which is a separate exponential subsystem in another module.
--
-- The instances below are a deliberately finite list of copyable carriers
-- used in the repo and tests. Adding a new carrier requires an explicit
-- instance rather than a default structural rule.

-- | Unit trivially copies and discards.
--
-- >>> copy (() :: ())
-- ((),())
-- >>> discard (() :: ())
-- ()
instance CopyT (,) (->) () where
  copyT u = (u, u)
  {-# INLINE copyT #-}

instance DiscardT (,) (->) () where
  discardT _ = ()
  {-# INLINE discardT #-}

-- | Numeric scalars copy and discard pointwise.
--
-- >>> copy (42 :: Int)
-- (42,42)
-- >>> discard (42 :: Int)
-- ()
instance CopyT (,) (->) Int where
  copyT a = (a, a)
  {-# INLINE copyT #-}

instance DiscardT (,) (->) Int where
  discardT _ = ()
  {-# INLINE discardT #-}

instance CopyT (,) (->) Integer where
  copyT a = (a, a)
  {-# INLINE copyT #-}

instance DiscardT (,) (->) Integer where
  discardT _ = ()
  {-# INLINE discardT #-}

instance CopyT (,) (->) Double where
  copyT a = (a, a)
  {-# INLINE copyT #-}

instance DiscardT (,) (->) Double where
  discardT _ = ()
  {-# INLINE discardT #-}

instance CopyT (,) (->) Float where
  copyT a = (a, a)
  {-# INLINE copyT #-}

instance DiscardT (,) (->) Float where
  discardT _ = ()
  {-# INLINE discardT #-}

-- | Booleans copy and discard.
--
-- >>> copy True
-- (True,True)
-- >>> discard True
-- ()
instance CopyT (,) (->) Bool where
  copyT a = (a, a)
  {-# INLINE copyT #-}

instance DiscardT (,) (->) Bool where
  discardT _ = ()
  {-# INLINE discardT #-}

-- | Products copy and discard as a whole value.
instance CopyT (,) (->) (a, b) where
  copyT ab = (ab, ab)
  {-# INLINE copyT #-}

instance DiscardT (,) (->) (a, b) where
  discardT _ = ()
  {-# INLINE discardT #-}

-- | Lists copy and discard as a whole value.
instance CopyT (,) (->) [a] where
  copyT as = (as, as)
  {-# INLINE copyT #-}

instance DiscardT (,) (->) [a] where
  discardT _ = ()
  {-# INLINE discardT #-}

-- | Maybe copies and discards as a whole value.
instance CopyT (,) (->) (Maybe a) where
  copyT m = (m, m)
  {-# INLINE copyT #-}

instance DiscardT (,) (->) (Maybe a) where
  discardT _ = ()
  {-# INLINE discardT #-}

-- * Free-syntax signatures for the bimonoid generators

-- | Copy: the contraction half of the comonoid.
--
-- The constructor carries a 'CopyT' constraint on the wiring tensor @w@,
-- resolved at pattern-match time rather than in the algebra context.
data SigCopy (w :: Type -> Type -> Type) arr rec a b where
  SigCopy ::
    (CopyT w arr a) =>
    SigCopy w arr rec a (w a a)

instance Algebra (SigCopy w) arr arr' where
  type Ctx (SigCopy w) arr arr' = ()
  alg emb _ SigCopy = emb (copyT @w)

-- | Discard: the weakening half of the comonoid.
--
-- The constructor carries a 'DiscardT' constraint on the wiring tensor @w@,
-- resolved at pattern-match time rather than in the algebra context.
data SigDiscard (w :: Type -> Type -> Type) arr rec a b where
  SigDiscard ::
    (DiscardT w arr a) =>
    SigDiscard w arr rec a (Unit w)

instance Algebra (SigDiscard w) arr arr' where
  type Ctx (SigDiscard w) arr arr' = ()
  alg emb _ SigDiscard = emb (discardT @w)

-- | Plus: the multiplication half of the monoid.
--
-- The constructor carries a 'MergeT' constraint on the wiring tensor @w@,
-- resolved at pattern-match time rather than in the algebra context.
data SigMerge (w :: Type -> Type -> Type) arr rec a b where
  SigMerge ::
    (MergeT w arr a) =>
    SigMerge w arr rec (w a a) a

instance Algebra (SigMerge w) arr arr' where
  type Ctx (SigMerge w) arr arr' = ()
  alg emb _ SigMerge = emb (mergeT @w)

-- | Zero: the unit half of the monoid.
--
-- The constructor carries a 'ZeroT' constraint on the wiring tensor @w@,
-- resolved at pattern-match time rather than in the algebra context.
data SigZero (w :: Type -> Type -> Type) arr rec a b where
  SigZero ::
    (ZeroT w arr a) =>
    SigZero w arr rec (Unit w) a

instance Algebra (SigZero w) arr arr' where
  type Ctx (SigZero w) arr arr' = ()
  alg emb _ SigZero = emb (zeroT @w)

-- | @K m@ copies and discards structurally: duplication and weakening are
-- performed in the monad around the unchanged value.
instance (Monad m) => CopyT (,) (K m) a where
  copyT = K $ \a -> pure (a, a)
  {-# INLINE copyT #-}

instance (Monad m) => DiscardT (,) (K m) a where
  discardT = K $ const (pure ())
  {-# INLINE discardT #-}

-- * Other wiring tensors

-- | The coproduct's merge is free for every object — the codiagonal,
-- uniform in a way the cartesian merge is not. This uniformity is the
-- coproduct fact the trace-to-iteration correspondence lives on:
-- @trace (either g g) = trace (g . mergeT)@ at 'Either'.
--
-- >>> (mergeT :: Either Int Int -> Int) (Left 3)
-- 3
-- >>> (mergeT :: Either Int Int -> Int) (Right 3)
-- 3
instance MergeT Either (->) a where
  mergeT = either id id
  {-# INLINE mergeT #-}
