{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE TypeFamilyDependencies #-}

-- | Linear-logic connectives over a base category.
--
-- This module surfaces the multiplicative–exponential fragment as
-- type-class structure: the multiplicative disjunction (@⅋@) with its
-- unit @⊥@ and one-way distributors, linear implication (@⊸@) as the
-- internal hom, and the exponential modalities @!@ / @?@.
module Circuit.Linear
  ( -- * Multiplicative disjunction
    Bot,
    Par (..),

    -- * Linear distributors and mix
    affineDistL,
    affineDistR,
    mix,

    -- * Linear implication (internal hom)
    Hom (..),

    -- * Exponentials
    Exponential (..),
    BangCopy (..),
    BangWeaken (..),
    WhyNotIntro (..),
    WhyNotMonoid (..),
    LinearBang,
    AffineBang,
    RelevantBang,
  )
where

import Circuit.Category (Category (..), K (..))
import Circuit.Tensor (Tensor, Unit)
import Data.Bifunctor (Bifunctor (..))
import Data.Kind (Type)
import Data.Void (Void, absurd)
import Prelude hiding (id, (.))

-- * Multiplicative disjunction

-- | Unit of the multiplicative disjunction (@⊥@).
type family Bot (p :: k -> k -> k) :: k

-- | Multiplicative disjunction action on a category.
--
-- 'parP' is the tensor product of morphisms.  The unitors witness that
-- @⊥ ⅋ a ≅ a@ and @a ⅋ ⊥ ≅ a@.
class (Category arr) => Par p arr where
  -- | Parallel composition under tensor.
  parP :: arr a b -> arr c d -> arr (p a c) (p b d)

  -- | Left unitor: @⊥ ⅋ a -> a@.
  unitlP :: arr (p (Bot p) a) a

  -- | Inverse left unitor: @a -> ⊥ ⅋ a@.
  unitlP' :: arr a (p (Bot p) a)

  -- | Right unitor: @a ⅋ ⊥ -> a@.
  unitrP :: arr (p a (Bot p)) a

  -- | Inverse right unitor: @a -> a ⅋ ⊥@.
  unitrP' :: arr a (p a (Bot p))

-- | The coproduct is the canonical tensor product on functions.
type instance Bot Either = Void

-- | Coproduct as multiplicative disjunction on functions.
--
-- The unit is the initial object @Void@; the unitors are the coproduct
-- injections absorbed by the universal property.
instance Par Either (->) where
  parP = bimap
  {-# INLINE parP #-}
  unitlP = either absurd id
  {-# INLINE unitlP #-}
  unitlP' = Right
  {-# INLINE unitlP' #-}
  unitrP = either id absurd
  {-# INLINE unitrP #-}
  unitrP' = Left
  {-# INLINE unitrP' #-}

-- | Coproduct as multiplicative disjunction on @K@ arrows.
instance (Monad m) => Par Either (K m) where
  parP (K f) (K g) =
    K $ \case
      Left a -> Left <$> f a
      Right c -> Right <$> g c
  {-# INLINE parP #-}
  unitlP = K $ either absurd pure
  {-# INLINE unitlP #-}
  unitlP' = K $ pure . Right
  {-# INLINE unitlP' #-}
  unitrP = K $ either pure absurd
  {-# INLINE unitrP #-}
  unitrP' = K $ pure . Left
  {-# INLINE unitrP' #-}

-- * Linear distributors and mix

-- | Left linear distributor: @A ⊗ (B ⅋ C) -> (A ⊗ B) ⅋ C@.
--
-- For @(,)@ and @Either@ this is the one-way product-over-coproduct map.
-- Note that @(_, Right c) = Right c@ discards the @a@; this is legal
-- affinely but not in strict MLL. The distributors already live in the
-- affine fragment. Compare 'Circuit.Tensor.Distributive.distl' / 'Circuit.Tensor.Distributive.distr',
-- which preserve the factor on both branches and are the strict
-- distributive laws; this function weakens the right branch.
--
-- >>> affineDistL (1 :: Int, Left "b")
-- Left (1,"b")
-- >>> affineDistL (1 :: Int, Right "c")
-- Right "c"
affineDistL :: (a, Either b c) -> Either (a, b) c
affineDistL (a, Left b) = Left (a, b)
affineDistL (_, Right c) = Right c
{-# INLINE affineDistL #-}

-- | Right linear distributor: @(B ⅋ C) ⊗ A -> B ⅋ (C ⊗ A)@.
--
-- Mirror of 'affineDistL': the same affine discard is present when the left
-- summand is taken.
affineDistR :: (Either b c, a) -> Either b (c, a)
affineDistR (Left b, _) = Left b
affineDistR (Right c, a) = Right (c, a)
{-# INLINE affineDistR #-}

-- | Mix: the canonical map @⊥ -> 1@ from tensor unit to tensor unit.
--
-- Every @⊥@-value is vacuous, so it maps to the unique tensor unit. The map
-- is trivial and carries no oracle; it is kept as the canonical mix witness.
mix :: Void -> ()
mix = absurd
{-# INLINE mix #-}

-- * Linear implication (internal hom)

-- | Closed monoidal structure: @A ⊸ B@ is the right adjoint of tensor.
--
-- Maps @A ⊗ B -> C@ correspond to maps @A -> B ⊸ C@ via 'curryH'/'uncurryH'.
-- 'evalLinear' is the counit @A ⊗ (A ⊸ B) -> B@ (hom on the right of the tensor).
-- That is the existing Chu convention; it differs from @uncurryH id@ by a
-- 'Circuit.Tensor.braid'.
--
-- Kind is fixed to 'Type' so type applications stay concrete (GHC 9.14
-- panics on kind-polymorphic @TypeApplications@ here).
class (Category arr) => Hom (t :: Type -> Type -> Type) (arr :: Type -> Type -> Type) where
  -- | The implication object @A ⊸ B@.
  --
  -- Indexed by the base arrow as well as the tensor, so @(->)@ and
  -- @Mat@ can both close @(,)@ without colliding.
  type HomT t arr a b :: Type

  -- | Evaluation counit @A ⊗ (A ⊸ B) -> B@.
  evalLinear ::
    arr (t a (HomT t arr a b)) b

  -- | Curry the left factor: @(A ⊗ B -> C) -> (A -> B ⊸ C)@.
  curryH ::
    arr (t a b) c ->
    arr a (HomT t arr b c)

  -- | Uncurry the left factor: @(A -> B ⊸ C) -> (A ⊗ B -> C)@.
  uncurryH ::
    arr a (HomT t arr b c) ->
    arr (t a b) c

-- | Cartesian closed structure on functions: implication collapses to
-- function space.
instance Hom (,) (->) where
  type HomT (,) (->) a b = a -> b
  evalLinear (a, f) = f a
  {-# INLINE evalLinear #-}
  curryH f a b = f (a, b)
  {-# INLINE curryH #-}
  uncurryH g (a, b) = g a b
  {-# INLINE uncurryH #-}

-- * Exponentials (! and ?)

-- | Exponential modality: object-level types for @!A@ and @?A@.
--
-- The structural rules are split into independent subclasses so that
-- affine and linear uses of the modality differ only in their constraint
-- sets, mirroring the 'Circuit.Bimonoid.Copy'/'Circuit.Bimonoid.Discard' split at the base-arrow level.
--
-- * @!A@ has a contraction half ('BangCopy') and a weakening half
--   ('BangWeaken').  Linear logic requires both; affine logic requires
--   only weakening.
-- * @?A@ has its unit rule ('WhyNotIntro') and its ⅋-monoid structure
--   ('WhyNotMonoid': 'mergeE' and 'zeroE').  In the vocabulary of
--   'Circuit.Bimonoid', these correspond respectively to
--   'Circuit.Bimonoid.Zero' (the unit) and 'Circuit.Bimonoid.Merge' (the
--   merge).
--
-- Naming: @!@ is 'Bang' and @?@ is 'WhyNot', standard linear-logic
-- vocabulary. 'BangWeaken' bundles two standard rules: weakening (@!A -> I@,
-- 'weaken') and dereliction (@!A -> A@, 'derelict'). 'zeroE' is the
-- @⅋@-unit introduction @⊥ -> ?A@, not a zero value; the name is retained
-- for 0.3.0.0. 'LinearBang', 'AffineBang' and 'RelevantBang' are constraint
-- bundles (both, weakening-only, contraction-only), not object formers.
class (Tensor t arr) => Exponential t arr where
  type Bang t arr a :: Type
  type WhyNot t arr a = result | result -> a

-- | Contraction half of @!A@: copy @!A → !A ⊗ !A@.
class (Exponential t arr) => BangCopy t arr where
  copyE ::
    arr (Bang t arr a) (t (Bang t arr a) (Bang t arr a))

-- | Weakening half of @!A@: dereliction @!A → A@ and discard @!A → I@.
class (Exponential t arr) => BangWeaken t arr where
  weaken ::
    arr (Bang t arr a) (Unit t)

  derelict ::
    arr (Bang t arr a) a

-- | Unit rule for @?A@: introduction @A → ?A@.
class (Exponential t arr) => WhyNotIntro t arr where
  introduce ::
    arr a (WhyNot t arr a)

-- | The ⅋-monoid structure on @?A@.
--
-- Dual to the @!@-comonoid ('BangCopy' / 'BangWeaken'), but living on the
-- par product (@⅋@) rather than the tensor product (@⊗@). 'mergeE' is the
-- multiplication @?A ⅋ ?A → ?A@ and 'zeroE' is the unit @⊥ → ?A@. At the
-- @Either@/@Void@ model these are the codiagonal and @absurd@; see the
-- 'Exponential' instance note.
class (Exponential t arr, Par p arr) => WhyNotMonoid t p arr where
  mergeE ::
    arr (p (WhyNot t arr a) (WhyNot t arr a)) (WhyNot t arr a)

  zeroE ::
    arr (Bot p) (WhyNot t arr a)

-- | Linear @!A@: both contraction and weakening.
type LinearBang t arr = (Exponential t arr, BangCopy t arr, BangWeaken t arr)

-- | Affine @!A@: weakening only.
type AffineBang t arr = (Exponential t arr, BangWeaken t arr)

-- | Relevant @!A@: contraction only.
type RelevantBang t arr = (Exponential t arr, BangCopy t arr)

-- | Cartesian collapse at @(,)@ / @(->)@: @!A ≅ A@ and 'WhyNot' has carrier
-- @[a]@.
--
-- The @?A@ operations are the coproduct model: with @Par = Either@ and
-- @Bot Either = Void@, 'mergeE' is necessarily the codiagonal
-- @either id id@ (it selects a branch, not concatenation) and 'zeroE' is
-- @absurd@. 'introduce' gives singletons. List concatenation with @[]@ as
-- unit is not implemented; the left/right unit oracles are vacuous with
-- respect to 'zeroE' because @Void@ is uninhabited.
instance Exponential (,) (->) where
  type Bang (,) (->) a = a
  type WhyNot (,) (->) a = [a]

instance BangCopy (,) (->) where
  copyE x = (x, x)
  {-# INLINE copyE #-}

instance BangWeaken (,) (->) where
  weaken _ = ()
  {-# INLINE weaken #-}
  derelict = id
  {-# INLINE derelict #-}

instance WhyNotIntro (,) (->) where
  introduce = pure
  {-# INLINE introduce #-}

instance WhyNotMonoid (,) Either (->) where
  mergeE = either id id
  {-# INLINE mergeE #-}
  zeroE = absurd
  {-# INLINE zeroE #-}
