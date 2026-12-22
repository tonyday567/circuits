{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE TypeFamilyDependencies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Tensor action and braiding for traced categories.
--
-- This module collects the cartesian and cocartesian structure over the
-- standard tensors @(,)@ and 'Either', plus the tensor action on morphisms.
--
-- The goal is to keep the core @FreeTrace@ syntax and 'Circuit.Syntax.eval' fold
-- independent of these structural details.
--
-- 'SemiTensor' / 'Tensor' / 'Symmetric' are kind-polymorphic, forming the
-- ladder from parallel composition through unitors to braiding; @Const@
-- is the forgetful semigroupoidal tensor that stops at the first rung.
module Circuit.Tensor
  ( -- * Schedule bias (also used by additive disjunction)
    Bias (..),

    -- * Tensor action and traced fusion
    Unit,
    Unital (..),
    SemiTensor (..),
    Tensor,
    Symmetric (..),

    -- * Derived swaps
    innerSwap,

    -- * Distributivity of two tensors (multiplicative over additive)
    Distributive (..),

    -- * Linear-logic unit
    Bot,

    -- * Forgetful semigroupoidal tensor
    Const (..),

    -- * Phantom injection
    ConstInject (..),
  )
where

import Circuit.Category (Category (..), K (..), (.>))
import Circuit.Category qualified as Cat (Op (..))
import Circuit.Trace (Assoc (..), OuterSwap (..))
import Data.Bifunctor (Bifunctor (..))
import Data.Kind (Type)
import Data.These (These (..))
import Data.Void (Void, absurd)
import Prelude hiding (id, (.))

-- $setup
-- >>> :set -XLambdaCase
-- >>> import Circuit.Knot (SigTrace (..), FreeTrace)
-- >>> import Circuit.Trace (Assoc (..), trace)
-- >>> import Circuit.Syntax (Syntax (..), eval, (:+:) (..))
-- >>> import Circuit.Category (K (..), runK, (.))
-- >>> import Data.Functor.Identity (Identity)
-- >>> import Prelude hiding (id, (.))

-- * Schedule bias

-- | Bias for ordered choice in shared-medium scheduling.
--
-- 'LeftFirst' and 'RightFirst' are used by shared-medium fusion in
-- "Circuit.Shared" (and by @circuits-repl@). 'Bias' lives here because
-- "Circuit.Shared" already imports "Circuit.Tensor" (for the tensor
-- classes); no linear-logic additive-disjunction instance currently uses it.
data Bias = LeftFirst | RightFirst
  deriving (Eq, Show)

-- * Tensor / Symmetric — tensor action on morphisms

-- | The unit object for a tensor @t@.
--
-- @t@ is an object-level bifunctor (@Either@, @(,)@, type-level @(+)@, …)
-- with kind @k -> k -> k@, not a morphism tensor.
type family Unit (t :: k -> k -> k) :: k

-- | Unit of the multiplicative disjunction (@⊥@).
--
-- Kept as an open family so a *-autonomous construction downstream can
-- instantiate it; "Circuit.Chu.Set"'s @type instance Bot (ChuPar r)@ is the
-- live user. The linear-logic fragment that introduced the name was demoted
-- on 22 Dec 2026 (storage/coffee-cards/circuits-linear-ambition.md).
type family Bot (p :: k -> k -> k) :: k

-- | The unit object structure of a tensor @t@ on a category @arr@.
--
-- 'unitl' and 'unitr' witness that the tensor has a unit object. This is
-- the planar fragment without the morphism-level tensor product: arrows
-- that are merely unital can introduce and eliminate the unit, but cannot
-- parallel-compose two arbitrary morphisms.
--
-- Splitting this out from 'Tensor' matters for premonoidal arrows such as
-- @Circuit.Prob@: the unitors are deterministic and embed cleanly, while
-- the general tensor product @tensor@ is not canonical.
--
-- Kind-polymorphic: @t@ and @arr@ share object kind (inferred via PolyKinds).
class (Category arr) => Unital t arr where
  -- | Left unitor: @I ⊗ a -> a@.
  unitl :: arr (t (Unit t) a) a

  -- | Inverse left unitor: @a -> I ⊗ a@.
  unitl' :: arr a (t (Unit t) a)

  -- | Right unitor: @a ⊗ I -> a@.
  unitr :: arr (t a (Unit t)) a

  -- | Inverse right unitor: @a -> a ⊗ I@.
  unitr' :: arr a (t a (Unit t))

-- | The semigroupoidal tensor action of @t@ on a category @arr@:
-- parallel composition on disjoint wires, before any unit structure.
--
-- 'tensor' is the tensor product of morphisms. Reassociation is inherited
-- from the 'Assoc' superclass; the unitors, for tensors that have them,
-- live in 'Unital', and the braiding in 'Symmetric'. Not every tensor climbs
-- the whole ladder: @Const@ is semigroupoidal only, since its would-be
-- right unitor would have to manufacture a payload from nothing.
--
-- Kind-polymorphic: @t@ and @arr@ share object kind (inferred via PolyKinds).
class (Category arr, Assoc t arr) => SemiTensor t arr where
  -- | Parallel composition: run two arrows on disjoint wires.
  --
  -- >>> tensor ((+1) :: Int -> Int) ((*2) :: Int -> Int) (3, 4)
  -- (4,8)
  tensor :: arr a b -> arr c d -> arr (t a c) (t b d)

-- | The tensor action of @t@ on a category @arr@, without braiding.
--
-- 'Tensor' names the combination: 'tensor' from 'SemiTensor' together
-- with the unit object structure from 'Unital'. The braiding stays at
-- 'Symmetric'.
--
-- Kind-polymorphic: @t@ and @arr@ share object kind (inferred via PolyKinds).
class (Unital t arr, SemiTensor t arr) => Tensor t arr

-- | The action of a tensor @t@ on a category @arr@, extended with a
-- symmetric braiding.
--
-- This is the self-action of a symmetric monoidal category: @t@ acts on
-- @arr@ by taking morphisms to morphisms over paired objects, and 'braid'
-- provides the symmetry.
class (Tensor t arr) => Symmetric t arr where
  -- | Symmetric braiding.
  --
  -- >>> braid (3, 4) :: (Int, Int)
  -- (4,3)
  braid :: arr (t a b) (t b a)

-- | Derived adjacent transposition: @t (t a b) c -> t (t a c) b@.
--
-- Composed from the canonical maps — 'braid', 'outerSwap', and 'assoc'' —
-- where 'braid' is available without an import cycle. It is /derived/:
-- not a class method, not an instance obligation. Where 'outerSwap' is
-- the half-braid swapping the two outer positions, 'innerSwap' swaps the
-- two inner ones, leaving the outermost channel in place.
--
-- >>> innerSwap ((1, 2), 3 :: Int) :: ((Int, Int), Int)
-- ((1,3),2)
innerSwap :: (Symmetric t arr, OuterSwap t arr) => arr (t (t a b) c) (t (t a c) b)
innerSwap = braid .> outerSwap .> assoc'
{-# INLINE innerSwap #-}

-- * The forgetful tensor

-- | The forgetful semigroupoidal tensor: payload projection with a
-- decorative phantom channel.
--
-- @Const ch i@ carries exactly one payload @i@; the channel type @ch@ is
-- decorative — a phantom that exists only to give the tensor its
-- two-parameter shape and is ignored by every operation, openly. 'tensor'
-- discards its first arrow and maps the payload with the second, so the
-- left input map is absorbed (committed from the input alone) rather than
-- run: on the left wire nothing is observable, by construction.
--
-- @Const@ is semigroupoidal only. There is no unit: the right unitor is
-- impossible, because it would have to eliminate a phantom unit by
-- manufacturing a payload from nothing; the left unitor, which merely
-- projects the sole payload, would be free, but one unitor is not a unit.
-- Braiding is impossible as well — a payload cannot be swapped with a
-- phantom. @Const@ therefore receives 'SemiTensor' and 'Assoc' instances
-- only, never 'Unital', 'Tensor', or 'Symmetric', and the witnesses in
-- "Axioma.SemiTensor" are named for these counterexamples.
newtype Const ch p = Const {payload :: p}
  deriving (Eq, Show)

-- | @Const ch@ is the payload functor: the phantom @ch@ is ignored and the
-- observation @p@ is mapped. The channel-instance corner needs this for
-- 'Circuit.Channel.Poles', whose emitted tensor is @Const@.
instance Functor (Const ch) where
  fmap f (Const x) = Const (f x)

instance Foldable (Const ch) where
  foldMap f (Const x) = f x

instance Traversable (Const ch) where
  traverse f (Const x) = Const <$> f x

-- | Reassociation for @Const@ is the payload identity: both directions
-- carry the payload across unchanged and only re-nest the phantoms around
-- it.
--
-- >>> assoc (Const 7 :: Const (Const Bool Char) Int)
-- Const {payload = Const {payload = 7}}
--
-- >>> assoc' (Const (Const 7) :: Const Char (Const Bool Int))
-- Const {payload = 7}
instance Assoc Const (->) where
  assoc (Const x) = Const (Const x)
  assoc' (Const (Const x)) = Const x

-- | The @Const@ tensor discards its first arrow and maps the payload with
-- the second — the left leg is the absorb.
--
-- >>> tensor (succ :: Char -> Char) (* 2) (Const 7 :: Const Char Int)
-- Const {payload = 14}
instance SemiTensor Const (->) where
  tensor _f g (Const x) = Const (g x)

-- * Distributivity

-- | Distributivity of a multiplicative tensor @d@ over an additive tensor @t@.
--
-- In a distributive monoidal category the product distributes over the sum:
-- @d a (t b c) ≅ t (d a b) (d a c)@ and @d (t a b) c ≅ t (d a c) (d b c)@,
-- and the additive unit is annihilated: @d a (Unit t) ≅ Unit t@.
--
-- For @d = (,)@ and @t = Either@ this is the ordinary distributivity of
-- cartesian product over coproduct, with @(a, Void) ≅ Void@.
class (Tensor d arr, Tensor t arr) => Distributive d t arr where
  -- | Left distributor: @d a (t b c) -> t (d a b) (d a c)@.
  distl :: arr (d a (t b c)) (t (d a b) (d a c))

  -- | Inverse left distributor.
  distl' :: arr (t (d a b) (d a c)) (d a (t b c))

  -- | Right distributor: @d (t a b) c -> t (d a c) (d b c)@.
  distr :: arr (d (t a b) c) (t (d a c) (d b c))

  -- | Inverse right distributor.
  distr' :: arr (t (d a c) (d b c)) (d (t a b) c)

  -- | Left annihilator: @d a (Unit t) -> Unit t@.
  annih :: arr (d a (Unit t)) (Unit t)

  -- | Inverse left annihilator.
  annih' :: arr (Unit t) (d a (Unit t))

type instance Unit (,) = ()

-- | Cartesian unit structure on functions.
--
-- Laws: 'unitl' = 'snd', 'unitl'' = @((),)@, 'unitr' = 'fst', 'unitr'' = @(,) ()@.
instance Unital (,) (->) where
  unitl ~((), a) = a
  {-# INLINE unitl #-}
  unitl' a = ((), a)
  {-# INLINE unitl' #-}
  unitr ~(a, ()) = a
  {-# INLINE unitr #-}
  unitr' a = (a, ())
  {-# INLINE unitr' #-}

-- | Cartesian tensor action on functions.
instance SemiTensor (,) (->) where
  tensor f g (a, c) = (f a, g c)
  {-# INLINE tensor #-}

-- | Cartesian tensor on functions: 'SemiTensor' with the 'Unital' unit.
instance Tensor (,) (->)

-- | Cartesian symmetry on functions.
instance Symmetric (,) (->) where
  braid (a, b) = (b, a)
  {-# INLINE braid #-}

-- | Distributivity of @(,)@ over 'Either' on functions.
--
-- >>> distl ('x', Left 1 :: Either Int Bool) :: Either (Char, Int) (Char, Bool)
-- Left ('x',1)
--
-- >>> distl ('x', Right True) :: Either (Char, Int) (Char, Bool)
-- Right ('x',True)
instance Distributive (,) Either (->) where
  distl (a, Left b) = Left (a, b)
  distl (a, Right c) = Right (a, c)
  {-# INLINE distl #-}
  distl' = \case
    Left (a, b) -> (a, Left b)
    Right (a, c) -> (a, Right c)
  {-# INLINE distl' #-}
  distr (Left a, c) = Left (a, c)
  distr (Right b, c) = Right (b, c)
  {-# INLINE distr #-}
  distr' = \case
    Left (a, c) -> (Left a, c)
    Right (b, c) -> (Right b, c)
  {-# INLINE distr' #-}
  annih = absurd . snd
  {-# INLINE annih #-}
  annih' = absurd
  {-# INLINE annih' #-}

-- | Cartesian unit structure on @K@ (effectful sequential product).
instance (Monad m) => Unital (,) (K m) where
  unitl = K $ \((), a) -> pure a
  {-# INLINE unitl #-}
  unitl' = K $ \a -> pure ((), a)
  {-# INLINE unitl' #-}
  unitr = K $ \(a, ()) -> pure a
  {-# INLINE unitr #-}
  unitr' = K $ \a -> pure (a, ())
  {-# INLINE unitr' #-}

-- | Cartesian tensor on @K@ (effectful sequential product).
instance (Monad m) => SemiTensor (,) (K m) where
  tensor (K f) (K g) =
    K $ \(a, c) -> do
      b <- f a
      d <- g c
      pure (b, d)
  {-# INLINE tensor #-}

-- | Cartesian tensor on @K@: 'SemiTensor' with the 'Unital' unit.
instance (Monad m) => Tensor (,) (K m)

instance (Monad m) => Symmetric (,) (K m) where
  braid = K $ \(a, b) -> pure (b, a)
  {-# INLINE braid #-}

-- | Distributivity of @(,)@ over 'Either' on @K m@.
instance (Monad m) => Distributive (,) Either (K m) where
  distl =
    K $
      pure . \case
        (a, Left b) -> Left (a, b)
        (a, Right c) -> Right (a, c)
  {-# INLINE distl #-}
  distl' =
    K $
      pure . \case
        Left (a, b) -> (a, Left b)
        Right (a, c) -> (a, Right c)
  {-# INLINE distl' #-}
  distr =
    K $
      pure . \case
        (Left a, c) -> Left (a, c)
        (Right b, c) -> Right (b, c)
  {-# INLINE distr #-}
  distr' =
    K $
      pure . \case
        Left (a, c) -> (Left a, c)
        Right (b, c) -> (Right b, c)
  {-# INLINE distr' #-}
  annih = K $ pure . absurd . snd
  {-# INLINE annih #-}
  annih' = K $ pure . absurd
  {-# INLINE annih' #-}

type instance Unit Either = Void

-- | Coproduct unit structure on functions.
--
-- Laws: 'unitl' eliminates 'Left', 'unitl'' injects 'Right'; 'unitr'
-- eliminates 'Right', 'unitr'' injects 'Left'.
instance Unital Either (->) where
  unitl = either absurd id
  {-# INLINE unitl #-}
  unitl' = Right
  {-# INLINE unitl' #-}
  unitr = either id absurd
  {-# INLINE unitr #-}
  unitr' = Left
  {-# INLINE unitr' #-}

-- | Coproduct tensor action on functions.
--
-- >>> tensor ((+1) :: Int -> Int) ((*2) :: Int -> Int) (Left 3 :: Either Int Int)
-- Left 4
--
-- >>> tensor ((+1) :: Int -> Int) ((*2) :: Int -> Int) (Right 3 :: Either Int Int)
-- Right 6
instance SemiTensor Either (->) where
  tensor = bimap
  {-# INLINE tensor #-}

-- | Coproduct tensor on functions: 'SemiTensor' with the 'Unital' unit.
instance Tensor Either (->)

-- | Coproduct symmetry on functions.
--
-- >>> braid (Left 3 :: Either Int Int) :: Either Int Int
-- Right 3
instance Symmetric Either (->) where
  braid = \case
    Left a -> Right a
    Right b -> Left b
  {-# INLINE braid #-}

-- | Coproduct unit structure on @K@ @m@.
instance (Monad m) => Unital Either (K m) where
  unitl = K $ either absurd pure
  {-# INLINE unitl #-}
  unitl' = K $ pure . Right
  {-# INLINE unitl' #-}
  unitr = K $ either pure absurd
  {-# INLINE unitr #-}
  unitr' = K $ pure . Left
  {-# INLINE unitr' #-}

-- | Coproduct tensor action on @K@ @m@.
--
-- >>> import Circuit.Category (K(..), runK)
-- >>> let f = K (\n -> pure (n + 1)) :: K IO Int Int
-- >>> let g = K (\n -> pure (n * 2)) :: K IO Int Int
-- >>> runK (tensor f g) (Left 3 :: Either Int Int)
-- Left 4
-- >>> runK (tensor f g) (Right 3 :: Either Int Int)
-- Right 6
instance (Monad m) => SemiTensor Either (K m) where
  tensor (K f) (K g) =
    K $ \case
      Left a -> Left <$> f a
      Right c -> Right <$> g c
  {-# INLINE tensor #-}

-- | Coproduct tensor on @K@ @m@: 'SemiTensor' with the 'Unital' unit.
instance (Monad m) => Tensor Either (K m)

-- | Coproduct symmetry on @K@ @m@.
instance (Monad m) => Symmetric Either (K m) where
  braid = K $ pure . braid
  {-# INLINE braid #-}

type instance Unit These = Void

-- | Inclusive unit structure on functions.
--
-- Laws: 'unitl' eliminates a vacuous 'This', 'unitl'' injects with 'That';
-- 'unitr' eliminates a vacuous 'That', 'unitr'' injects with 'This'.
instance Unital These (->) where
  unitl (That a) = a
  unitl (This v) = absurd v
  unitl (These v _) = absurd v
  {-# INLINE unitl #-}
  unitl' = That
  {-# INLINE unitl' #-}
  unitr (This a) = a
  unitr (That v) = absurd v
  unitr (These _ v) = absurd v
  {-# INLINE unitr #-}
  unitr' = This
  {-# INLINE unitr' #-}

-- | Inclusive tensor action on functions.
instance SemiTensor These (->) where
  tensor = bimap
  {-# INLINE tensor #-}

-- | Inclusive tensor on functions: 'SemiTensor' with the 'Unital' unit.
instance Tensor These (->)

-- | Inclusive symmetry on functions.
instance Symmetric These (->) where
  braid (This a) = That a
  braid (That b) = This b
  braid (These a b) = These b a
  {-# INLINE braid #-}

-- | Inclusive unit structure on @K@ @m@.
instance (Monad m) => Unital These (K m) where
  unitl = K $ \case
    That a -> pure a
    This v -> absurd v
    These v _ -> absurd v
  {-# INLINE unitl #-}
  unitl' = K $ pure . That
  {-# INLINE unitl' #-}
  unitr = K $ \case
    This a -> pure a
    That v -> absurd v
    These _ v -> absurd v
  {-# INLINE unitr #-}
  unitr' = K $ pure . This
  {-# INLINE unitr' #-}

-- | Inclusive tensor action on @K@ @m@.
instance (Monad m) => SemiTensor These (K m) where
  tensor (K f) (K g) =
    K $ \case
      This a -> This <$> f a
      That c -> That <$> g c
      These a c -> These <$> f a <*> g c
  {-# INLINE tensor #-}

-- | Inclusive tensor on @K@ @m@: 'SemiTensor' with the 'Unital' unit.
instance (Monad m) => Tensor These (K m)

-- | Inclusive symmetry on @K@ @m@.
instance (Monad m) => Symmetric These (K m) where
  braid =
    K $
      pure . \case
        This a -> That a
        That b -> This b
        These a b -> These b a
  {-# INLINE braid #-}

-- | Opposite category: unitors are reversed along with the base arrow.
instance (Unital t arr) => Unital t (Cat.Op arr) where
  unitl = Cat.Op unitl'
  unitl' = Cat.Op unitl
  unitr = Cat.Op unitr'
  unitr' = Cat.Op unitr

-- * Phantom injection

-- | Inject a payload into the phantom @Const@ grammar. The channel slot
-- is parametric: @ConstInject@ gives one arrow @o -> Const ch o@ for
-- every phantom @ch@. The serial (@Pro@) factorisation uses it to cut the
-- output channel.
class (Category arr) => ConstInject arr where
  constIn :: arr o (Const ch o)

-- | @(->)@ injects into @Const@.
instance ConstInject (->) where
  constIn = Const
  {-# INLINE constIn #-}

-- | @K m@ injects into @Const@.
instance (Monad m) => ConstInject (K m) where
  constIn = K $ pure . Const
  {-# INLINE constIn #-}
