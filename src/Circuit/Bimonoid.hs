{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | The bimonoid layer of circuit wiring.
--
-- 'Copy', 'Discard', 'Merge' and 'Zero' are the tensor-generic dictionaries
-- for copying, discarding, merging and introducing channel objects over a
-- wiring tensor @t@. The tensor is an explicit class parameter: at the
-- cartesian tensor write @Copy (,) arr a@, or let GHC infer @t ~ (,)@ from an
-- argument such as a pair (the methods carry @t@ in the argument type for
-- 'merge' and 'copy'; @Unit t@ is a non-injective type family so 'zero' and
-- 'discard' may need @\@(,)@ or a signature). 'CopyDiscard t', 'MergeZero t'
-- and 'Bimonoid t' bundle the capabilities over one tensor.
--
-- Laws (instance obligations, not checked by the class): 'copy' and
-- 'discard' form a comonoid relative to the tensor's braiding and unitors
-- (cocommutative where 'braid' exists, 'discard' the counit); 'merge' and
-- 'zero' form a monoid relative to the tensor's associator and unitors
-- (commutativity is an instance property, not a class requirement);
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
  ( -- * Tensor-generic bimonoid classes
    Copy (..),
    Discard (..),
    Merge (..),
    Zero (..),

    -- * Bundles
    CopyDiscard,
    MergeZero,
    Bimonoid,

    -- * Free-syntax signatures
    SigCopy (..),
    SigDiscard (..),
    SigMerge (..),
    SigZero (..),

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
class Merge t arr a where
  merge :: arr (t a a) a

-- | The neutral element under the wiring tensor.
class Zero t arr a where
  zero :: arr (Unit t) a

-- | The bundled monoid over one wiring tensor.
type MergeZero t arr a = (Merge t arr a, Zero t arr a)

-- | The unit type carries the trivial monoid.
--
-- >>> merge ((), ()) :: ()
-- ()
-- >>> zero @(,) () :: ()
-- ()
instance Merge (,) (->) () where
  merge _ = ()
  {-# INLINE merge #-}

instance Zero (,) (->) () where
  zero _ = ()
  {-# INLINE zero #-}

-- | Numeric carriers.  'merge' is addition, 'zero' is 0.
--
-- >>> merge (1, 2) :: Int
-- 3
-- >>> zero @(,) () :: Int
-- 0
-- >>> merge (1.0, 2.0) :: Double
-- 3.0
-- >>> zero @(,) () :: Double
-- 0.0
instance Merge (,) (->) Int where
  merge = uncurry (+)
  {-# INLINE merge #-}

instance Zero (,) (->) Int where
  zero _ = 0
  {-# INLINE zero #-}

instance Merge (,) (->) Integer where
  merge = uncurry (+)
  {-# INLINE merge #-}

instance Zero (,) (->) Integer where
  zero _ = 0
  {-# INLINE zero #-}

instance Merge (,) (->) Double where
  merge = uncurry (+)
  {-# INLINE merge #-}

instance Zero (,) (->) Double where
  zero _ = 0
  {-# INLINE zero #-}

instance Merge (,) (->) Float where
  merge = uncurry (+)
  {-# INLINE merge #-}

instance Zero (,) (->) Float where
  zero _ = 0
  {-# INLINE zero #-}

-- | Boolean monoid under disjunction.
--
-- Idempotent because @True || True = True@.
--
-- >>> merge (True, False) :: Bool
-- True
-- >>> zero @(,) () :: Bool
-- False
instance Merge (,) (->) Bool where
  merge = uncurry (||)
  {-# INLINE merge #-}

instance Zero (,) (->) Bool where
  zero _ = False
  {-# INLINE zero #-}

-- | Componentwise 'merge' on pairs.
--
-- >>> merge ((3, 4), (5, 6)) :: (Int, Int)
-- (8,10)
instance (Merge (,) (->) a, Merge (,) (->) b) => Merge (,) (->) (a, b) where
  merge ((a, b), (a', b')) = (merge (a, a'), merge (b, b'))
  {-# INLINE merge #-}

instance (Zero (,) (->) a, Zero (,) (->) b) => Zero (,) (->) (a, b) where
  zero u = (zero @(,) u, zero @(,) u)
  {-# INLINE zero #-}

-- | Lists via elementwise 'merge', padded with 'zero'.
--
-- For lists of unequal length, the shorter list is implicitly extended
-- with the element 'zero'. The unit is the empty list.
--
-- >>> merge ([1, 2], [3, 4, 5]) :: [Int]
-- [4,6,5]
-- >>> merge ([], [3, 4, 5]) :: [Int]
-- [3,4,5]
instance (Merge (,) (->) a, Zero (,) (->) a) => Merge (,) (->) [a] where
  merge (xs, ys) = go xs ys
    where
      go [] [] = []
      go [] (y : ys') = merge (zero @(,) (), y) : go [] ys'
      go (x : xs') [] = merge (x, zero @(,) ()) : go xs' []
      go (x : xs') (y : ys') = merge (x, y) : go xs' ys'
  {-# INLINE merge #-}

instance Zero (,) (->) [a] where
  zero _ = []
  {-# INLINE zero #-}

-- * Copy / Discard: comonoid structure on channel objects

-- | Copy a value into the tensor product with itself.
--
-- Laws:
--
-- @
--   fst . copy = id              -- left unit
--   snd . copy = id              -- right unit
--   (copy × id) . copy = (id × copy) . copy  -- coassociativity
--   braid . copy = copy          -- cocommutativity
-- @
class Copy t arr a where
  copy :: arr a (t a a)

-- | Discard a value to the tensor unit.
class Discard t arr a where
  discard :: arr a (Unit t)

-- | The bundled comonoid over one wiring tensor.
type CopyDiscard t arr a = (Copy t arr a, Discard t arr a)

-- | All four structural capabilities over one wiring tensor.
--
-- This is a constraint synonym implemented as an empty class with a blanket
-- instance: one quantified constraint can carry all four dictionaries. It
-- imposes no law and no compatibility check; see the module header for the
-- laws instances are expected to obey.
class (Copy t arr a, Discard t arr a, Merge t arr a, Zero t arr a) => Bimonoid t arr a

instance (Copy t arr a, Discard t arr a, Merge t arr a, Zero t arr a) => Bimonoid t arr a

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
-- conversely. These are the only dictionaries at any tensor; the tensor is
-- the explicit class parameter, so no separate pair route exists.
-- @Dagger FinRel@ exposes all four dualities in the circuits-rel oracle.
--
-- >>> let d = copy @(,) @(Dagger (->)) @Int :: Dagger (->) Int (Int, Int)
-- >>> front d 5
-- (5,5)
-- >>> back d (2, 3)
-- 5
instance (Copy t arr a, Merge t arr a) => Copy t (Dagger arr) a where
  copy = Dagger (copy @t) (merge @t)
  {-# INLINE copy #-}

instance (Discard t arr a, Zero t arr a) => Discard t (Dagger arr) a where
  discard = Dagger (discard @t) (zero @t)
  {-# INLINE discard #-}

instance (Merge t arr a, Copy t arr a) => Merge t (Dagger arr) a where
  merge = Dagger (merge @t) (copy @t)
  {-# INLINE merge #-}

instance (Zero t arr a, Discard t arr a) => Zero t (Dagger arr) a where
  zero = Dagger (zero @t) (discard @t)
  {-# INLINE zero #-}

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
-- 'Copy' / 'Discard' dictionary at construction or fold time; the
-- dictionaries below are that explicit capability for selected base types.
--
-- Two limits are worth stating plainly. First, the base arrow @(->)@ is
-- unrestricted: @Lift (\x -> (x, x))@ copies any value without a 'Copy'
-- instance, so nothing stops silent copying at the base category. Second,
-- this is unrelated to @Circuit.Linear@'s @!A@ / 'Circuit.Linear.Bang',
-- which is a separate exponential subsystem in another module.
--
-- The instances below are a deliberately finite list of copyable carriers
-- used in the repo and tests. Adding a new carrier requires an explicit
-- instance rather than a default structural rule.

-- | Unit trivially copies and discards.
--
-- >>> copy @(,) (() :: ())
-- ((),())
-- >>> discard @(,) (() :: ())
-- ()
instance Copy (,) (->) () where
  copy u = (u, u)
  {-# INLINE copy #-}

instance Discard (,) (->) () where
  discard _ = ()
  {-# INLINE discard #-}

-- | Numeric scalars copy and discard pointwise.
--
-- >>> copy @(,) (42 :: Int)
-- (42,42)
-- >>> discard @(,) (42 :: Int)
-- ()
instance Copy (,) (->) Int where
  copy a = (a, a)
  {-# INLINE copy #-}

instance Discard (,) (->) Int where
  discard _ = ()
  {-# INLINE discard #-}

instance Copy (,) (->) Integer where
  copy a = (a, a)
  {-# INLINE copy #-}

instance Discard (,) (->) Integer where
  discard _ = ()
  {-# INLINE discard #-}

instance Copy (,) (->) Double where
  copy a = (a, a)
  {-# INLINE copy #-}

instance Discard (,) (->) Double where
  discard _ = ()
  {-# INLINE discard #-}

instance Copy (,) (->) Float where
  copy a = (a, a)
  {-# INLINE copy #-}

instance Discard (,) (->) Float where
  discard _ = ()
  {-# INLINE discard #-}

-- | Booleans copy and discard.
--
-- >>> copy @(,) True
-- (True,True)
-- >>> discard @(,) True
-- ()
instance Copy (,) (->) Bool where
  copy a = (a, a)
  {-# INLINE copy #-}

instance Discard (,) (->) Bool where
  discard _ = ()
  {-# INLINE discard #-}

-- | Products copy and discard as a whole value.
instance Copy (,) (->) (a, b) where
  copy ab = (ab, ab)
  {-# INLINE copy #-}

instance Discard (,) (->) (a, b) where
  discard _ = ()
  {-# INLINE discard #-}

-- | Lists copy and discard as a whole value.
instance Copy (,) (->) [a] where
  copy as = (as, as)
  {-# INLINE copy #-}

instance Discard (,) (->) [a] where
  discard _ = ()
  {-# INLINE discard #-}

-- | Maybe copies and discards as a whole value.
instance Copy (,) (->) (Maybe a) where
  copy m = (m, m)
  {-# INLINE copy #-}

instance Discard (,) (->) (Maybe a) where
  discard _ = ()
  {-# INLINE discard #-}

-- * Free-syntax signatures for the bimonoid generators

-- | Copy: the contraction half of the comonoid.
--
-- The constructor carries a 'Copy' constraint on the wiring tensor @w@,
-- resolved at pattern-match time rather than in the algebra context.
data SigCopy (w :: Type -> Type -> Type) arr rec a b where
  SigCopy ::
    (Copy w arr a) =>
    SigCopy w arr rec a (w a a)

instance Algebra (SigCopy w) arr arr' where
  type Ctx (SigCopy w) arr arr' = ()
  alg emb _ SigCopy = emb (copy @w)

-- | Discard: the weakening half of the comonoid.
--
-- The constructor carries a 'Discard' constraint on the wiring tensor @w@,
-- resolved at pattern-match time rather than in the algebra context.
data SigDiscard (w :: Type -> Type -> Type) arr rec a b where
  SigDiscard ::
    (Discard w arr a) =>
    SigDiscard w arr rec a (Unit w)

instance Algebra (SigDiscard w) arr arr' where
  type Ctx (SigDiscard w) arr arr' = ()
  alg emb _ SigDiscard = emb (discard @w)

-- | Plus: the multiplication half of the monoid.
--
-- The constructor carries a 'Merge' constraint on the wiring tensor @w@,
-- resolved at pattern-match time rather than in the algebra context.
data SigMerge (w :: Type -> Type -> Type) arr rec a b where
  SigMerge ::
    (Merge w arr a) =>
    SigMerge w arr rec (w a a) a

instance Algebra (SigMerge w) arr arr' where
  type Ctx (SigMerge w) arr arr' = ()
  alg emb _ SigMerge = emb (merge @w)

-- | Zero: the unit half of the monoid.
--
-- The constructor carries a 'Zero' constraint on the wiring tensor @w@,
-- resolved at pattern-match time rather than in the algebra context.
data SigZero (w :: Type -> Type -> Type) arr rec a b where
  SigZero ::
    (Zero w arr a) =>
    SigZero w arr rec (Unit w) a

instance Algebra (SigZero w) arr arr' where
  type Ctx (SigZero w) arr arr' = ()
  alg emb _ SigZero = emb (zero @w)

-- | @K m@ copies and discards structurally: duplication and weakening are
-- performed in the monad around the unchanged value.
instance (Monad m) => Copy (,) (K m) a where
  copy = K $ \a -> pure (a, a)
  {-# INLINE copy #-}

instance (Monad m) => Discard (,) (K m) a where
  discard = K $ const (pure ())
  {-# INLINE discard #-}

-- * Other wiring tensors

-- | The coproduct's merge is free for every object — the codiagonal,
-- uniform in a way the cartesian merge is not. This uniformity is the
-- coproduct fact the trace-to-iteration correspondence lives on:
-- @trace (either g g) = trace (g . merge)@ at 'Either'.
--
-- >>> (merge :: Either Int Int -> Int) (Left 3)
-- 3
-- >>> (merge :: Either Int Int -> Int) (Right 3)
-- 3
instance Merge Either (->) a where
  merge = either id id
  {-# INLINE merge #-}
