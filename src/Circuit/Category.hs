{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}

-- | Local category hierarchy without object constraints.
--
-- 'Category' is local so morphisms can carry an associated object
-- constraint.  This version removes the constraint-family apparatus:
-- objects are unconstrained at the type level and legitimacy is an
-- audit concern rather than a discharge concern.
--
-- == Operator convention
--
-- The tip of the operator points in the direction of data flow.
--
-- * @|@ means /apply/ to a value: @('|>')@ feeds a value into a function
--   (forward application, like @&@). Backward application ((<|)) is not
--   provided: it duplicates @'$'@ and collides with
--   'Data.List.NonEmpty.NonEmpty' — kept off the vocabulary deliberately.
-- * @.@ means /compose/ morphisms: @('.>')@ is forward composition,
--   @('.')@ is backward composition as usual, and @('<.')@ is the same
--   backward composition under a non-Prelude name.
--
-- The function category @(->)@ is the basic instance. At this level a
-- stateful counter is just an update paired with an observation:
--
-- >>> let counter (n, i) = (n + i, n)
-- >>> counter (0, 1)
-- (1,0)
module Circuit.Category
  ( Category (..),
    Profunctor (..),
    (.>),
    (<.),
    (|>),
    K (..),
    State,
    Store,
    Comonad (..),
    CoK (..),
    Dist (..),
    BiK (..),
    Op (..),
    FunctionLike (..),
    Uniform,
    Pos,
    Dir,
    Dirichlet,
  )
where

import Control.Monad ((<=<))
import Data.Functor.Identity (Identity (..))
import Data.Kind (Type)
import Prelude hiding (id, (.))

-- $setup
-- >>> import Data.Functor.Identity (Identity (..))

-- | A category without object constraints.
--
-- @Ob arr a@ is gone; every object is mentionable.  Lawfulness is
-- checked by the axioma oracles rather than by type-level discharge.
class Category (arr :: k -> k -> Type) where
  -- | Identity morphism.
  id :: arr a a

  -- | Composition (right-to-left).
  (.) :: arr b c -> arr a b -> arr a c

-- | Forward composition. @f .> g = g . f@
(.>) :: (Category arr) => arr a b -> arr b c -> arr a c
f .> g = g . f
{-# INLINE (.>) #-}

infixr 9 .>

-- | Backward composition (non-Prelude name for '(.)').
--
-- @f <. g = f . g@, so data flows from @g@ to @f@.
(<.) :: (Category arr) => arr b c -> arr a b -> arr a c
(<.) = (.)
{-# INLINE (<.) #-}

infixr 9 <.

-- | Forward application. @x |> f = f x@
(|>) :: a -> (a -> b) -> b
x |> f = f x
{-# INLINE (|>) #-}

infixl 1 |>

-- | Unconstrained function category.
instance Category (->) where
  id x = x
  (f . g) x = f (g x)

-- | A profunctor: contravariant in its input and covariant in its output.
--
-- The laws are
--
-- > dimap id id = id
-- > dimap (f . g) (h . i) = dimap g h . dimap f i
--
-- >>> dimap (+ 1) (* 2) (+ 3) 4
-- 16
--
-- 'lmap' and 'rmap' are the one-sided maps. Supply either 'dimap' or both
-- one-sided maps; the defaults define each spelling through the other. As with
-- 'Category', the laws are checked by the axioma oracles rather than discharged
-- here.
class Profunctor p where
  -- | Map the input contravariantly and the output covariantly.
  dimap :: (a -> b) -> (c -> d) -> p b c -> p a d
  dimap f g = lmap f . rmap g

  -- | Map only the input.
  lmap :: (a -> b) -> p b c -> p a c
  lmap f = dimap f id

  -- | Map only the output.
  rmap :: (b -> c) -> p a b -> p a c
  rmap = dimap id

  {-# MINIMAL dimap | lmap, rmap #-}

-- | Functions are profunctors by pre- and post-composition.
instance Profunctor (->) where
  dimap f g h = g . h . f
  {-# INLINE dimap #-}

-- | Kleisli arrows of a monad, named locally.
newtype K m a b = K {runK :: a -> m b}

instance (Monad m) => Category (K m) where
  id = K pure
  K f . K g = K (f <=< g)

-- | A comonad, named locally.
--
-- As with 'Category', the laws are an audit concern rather than a discharge
-- concern: 'extract' and 'duplicate' should satisfy the comonad laws, and
-- the oracles for that live in the axioma suite, not here.
class (Functor w) => Comonad w where
  -- | Extract the value at the current position.
  extract :: w a -> a

  -- | Present the space of contexts: each position expands to a position of
  -- positions.
  duplicate :: w a -> w (w a)

  -- | Extend a context-dependent computation over a comonadic value.
  extend :: (w a -> b) -> w a -> w b
  extend f wa = fmap f (duplicate wa)

-- | The identity comonad.
instance Comonad Identity where
  extract = runIdentity
  duplicate = Identity

instance Comonad ((,) s) where
  extract = snd
  duplicate (s, a) = (s, (s, a))

-- | State at the pair/function corner, with the next state first.
--
-- 'State' and 'Store' are the two composites of the product/exponential
-- adjunction:
--
-- @
-- F o = (o, s)     U o = s -> o     F ⊣ U
-- @
--
-- 'State' is @U . F@ (up to next-state-first pair order), the indexed monad
-- of the adjunction: return is the unit, join is @U ε@, and the monad laws
-- are the triangle identities. The operations are forced by parametricity
-- rather than chosen:
--
-- @
-- return o ch = (ch, o)
-- join f ch = let (ch', g) = f ch; (ch'', o) = g ch' in (ch'', o)
-- @
--
-- 'State' is an analytical view rather than a machine wrapper: the index
-- names do not by themselves assign state semantics to a two-lane morphism.
type State ch ch' o = ch -> (ch', o)

-- | Store at the pair/function corner, position first.
--
-- 'Store' is @F . U@, the indexed comonad of the same adjunction: extract is
-- the counit, duplicate is @F η@, inserting another function layer:
--
-- @
-- extract (ch, f) = f ch
-- duplicate (ch, f) = (ch, \ch' -> (ch', f))
-- @
--
-- Again the operations are forced by parametricity. The same Store shape
-- occurs in lens encodings with different parameter roles; those roles come
-- from the surrounding body and its named legs.
type Store ch ch' o = (ch, ch' -> o)

-- | Co-Kleisli arrows of a comonad, named locally.
--
-- The dual seat of @K@.  Note that @Op (K m)@ is a Kleisli arrow reversed
-- (@b -> m a@), not a co-Kleisli arrow (@c a -> b@): the flip reverses the
-- arrow but not the modality, so @CoK@ is genuinely new furniture.
--
-- >>> let f = CoK (\(Identity a) -> a + 1) :: CoK Identity Int Int
-- >>> runCoK f (Identity 4)
-- 5
newtype CoK c a b = CoK {runCoK :: c a -> b}

instance (Comonad c) => Category (CoK c) where
  id = CoK extract
  CoK g . CoK f = CoK (\ca -> g (extend f ca))

-- | A distributive law commuting a comonad over a monad.
--
-- @dist :: w (m a) -> m (w a)@ moves the comonadic context outside the
-- monadic layer. Here it supplies the 'Category' composition for @BiK@; the
-- product comonad instance @Dist ((,) s) m@ is provided for every 'Monad' @m@.
class (Comonad w, Monad m) => Dist w m where
  -- | Commute a comonadic context of monadic values into a monadic value of
  -- comonadic contexts.
  dist :: w (m a) -> m (w a)

instance (Monad m) => Dist ((,) s) m where
  dist (s, mb) = (s,) <$> mb

-- | Arrows from a @w@-context input to a monadic output.
--
-- @BiK w m a b@ wraps a function @w a -> m b@. When 'Dist' @w@ @m@ holds it
-- is a category: 'id' is @pure . extract@, and composition extends the first
-- arrow, distributes the context over the monad, and binds the second arrow.
-- 'runBiK' unwraps the underlying function.
newtype BiK w m a b = BiK {runBiK :: w a -> m b}

instance (Dist w m) => Category (BiK w m) where
  id = BiK (pure . extract)
  BiK g . BiK f = BiK (\wa -> dist (extend f wa) >>= g)

-- | The opposite category: morphisms are reversed.
--
-- @Op arr a b@ is the same hom-set as @arr b a@.  This is the arrow used to
-- make the @Set^op@ rung of the polynomial equipment explicit.
newtype Op arr a b = Op {runOp :: arr b a}

instance (Category arr) => Category (Op arr) where
  id :: forall a. Op arr a a
  id = Op id
  {-# INLINE id #-}

  (.) :: forall a b c. Op arr b c -> Op arr a b -> Op arr a c
  Op g . Op f = Op (f . g)
  {-# INLINE (.) #-}

-- | Categories that can embed pure functions as morphisms.
--
-- This is the canonical functor from the function category @(->)@ into
-- @arr@. It is useful for lifting decision procedures (e.g. bias in a
-- race) into arrows such as Kleisli categories.
class (Category arr) => FunctionLike arr where
  -- | Lift a pure function into the arrow.
  function :: (a -> b) -> arr a b

-- | Functions embed as themselves.
instance FunctionLike (->) where
  function = id
  {-# INLINE function #-}

-- | Kleisli arrows embed pure functions by returning the result in the
-- monad.
instance (Monad m) => FunctionLike (K m) where
  function f = K (pure . f)

-- | Interface objects: one direction set at every position.
--
-- The category vocabulary above names morphisms and their companions; these
-- four names are the object side. A @Uniform i o@ interface has @o@
-- positions and @i@ directions at every position. 'Pos' and 'Dir' project
-- those coordinates, and 'Dirichlet' is the Day-× product: positions pair
-- and directions pair. There are no term values or choice objects here.

-- | A uniform interface with directions @i@ and positions @o@.
data Uniform (i :: Type) (o :: Type)

-- | Position set: the outputs.
--
-- >>> (7 :: Dir (Uniform Int String), "s" :: Pos (Uniform Int String))
-- (7,"s")
type family Pos (p :: Type) :: Type where
  Pos (Uniform i o) = o

-- | Direction set: the inputs.
type family Dir (p :: Type) :: Type where
  Dir (Uniform i o) = i

-- | The Day-× (Dirichlet) product of uniform interfaces: positions pair and
-- directions pair. It is the Day convolution induced by the product on
-- direction sets, and uniform interfaces are closed under it.
--
-- > Dirichlet (Uniform i o) (Uniform j p) = Uniform (i, j) (o, p)
type family Dirichlet (p :: Type) (q :: Type) :: Type where
  Dirichlet (Uniform i o) (Uniform j p) = Uniform (i, j) (o, p)
