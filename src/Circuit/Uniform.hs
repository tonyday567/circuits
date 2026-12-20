{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}

-- | Uniform interfaces: one direction set at every position.
--
-- A @Uniform i o@ interface has @o@ positions and @i@ directions at every
-- position. 'Pos' and 'Dir' project those coordinates, 'Dirichlet' is the
-- Day-× tensor (positions and directions pair), and 'Eval' is the interface's
-- value at a context: a chosen position together with an assignment of every
-- direction into the context.
--
-- There is no polynomial grammar here: no term language and no choice objects.
module Circuit.Uniform
  ( Uniform,
    Pos,
    Dir,
    Dirichlet,
    Eval (At),
  )
where

import Data.Kind (Type)

-- $setup
-- >>> import Circuit.Uniform
-- >>> import Prelude

-- | A uniform interface with directions @i@ and positions @o@.
--
-- A phantom tag: interface values live in 'Eval', not here.
data Uniform i o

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

-- | A value of a uniform interface at a context @x@: a chosen position @o@
-- together with an assignment of every direction @i@ into @x@. This is the
-- interface functor @o y^i@ applied to @x@.
--
-- >>> case (At 5 (\d -> d + 1) :: Eval (Uniform Int Int) Int) of At o k -> (o, k 3)
-- (5,4)
--
-- The Day-× tensor pairs positions and pairs directions. The two sides are
-- definitionally the same type, so a tensor witness would just be 'id':
--
-- >>> case (At ((), "o") (\(n, c) -> show n ++ [c]) :: Eval (Dirichlet (Uniform Int ()) (Uniform Char String)) String) of At p k -> (p, k (2, 'a'))
-- (((),"o"),"2a")
--
-- >>> case fmap (* 2) (At 5 (\d -> d + 1) :: Eval (Uniform Int Int) Int) of At o k -> (o, k 3)
-- (5,8)
data Eval (p :: Type) (x :: Type) where
  At :: o -> (i -> x) -> Eval (Uniform i o) x

instance Functor (Eval p) where
  fmap f (At o k) = At o (f . k)
