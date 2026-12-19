{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}

-- | Monomial interfaces and the Dirichlet product.
--
-- 'Circuit.Poly' keeps only the load-bearing monomial fragment of the old
-- polynomial grammar. An interface @Mono i o@ is the monomial @o y^i@:
-- @i@ directions (inputs) and @o@ positions (outputs). 'Pos' and 'Dir' read
-- the two coordinates directly; there is no @'Either' 'Void'@ or unit
-- padding.
--
-- The Dirichlet (parallel) product is derived from the Mono pair:
--
-- > PTensor (Mono i o) (Mono j p) = Mono (i, j) (o, p)
--
-- so two interfaces that fire together are one monomial whose directions and
-- positions are products. 'tensorMono' states the equality at the value
-- level: the two sides are the same type.
--
-- Choice interfaces (@Sum@\/@Prod@ objects), composition (@Comp@), the
-- netlist view, prisms, and the @Morphism@ term language are parked. Nothing
-- in the fleet needed them.
--
-- A 'Lens' is the pair @(get, put)@ itself, not a term interpreted by a
-- morphism evaluator.
--
-- Worked examples appear as doctest chunks below: monomial values, the
-- Dirichlet tensor, Moore round trips, lenses, and the universal pairing.
module Circuit.Poly
  ( -- * Monomial interfaces
    Poly,
    Mono,
    Pos,
    Dir,
    PTensor,
    tensorMono,

    -- * Monomial values
    Eval (..),

    -- * Polynomial Moore machines
    MooreP,
    moorePAsEval,
    evalAsMooreP,

    -- * Cells
    cellAsEval,
    evalAsCell,

    -- * Lenses
    Lens,
    lens,
    uniformLens,
    applyLens,
    composeLens,
  )
where

import Circuit.Channel (Channel (..), Moore)
import Data.Kind (Type)

-- $setup
-- >>> import Circuit.Channel (Channel (..))
-- >>> import Circuit.Poly
-- >>> import Prelude

-- | The monomial kind: one object @Mono i o@ = @o y^i@, with directions
-- @i@ and positions @o@.
data Poly = MonoI Type Type

-- | The monomial interface @o y^i@: @i@ directions and @o@ positions.
type Mono i o = 'MonoI i o

-- | Position set: the outputs.
type family Pos (p :: Poly) :: Type where
  Pos ('MonoI i o) = o

-- | Direction set: the inputs.
type family Dir (p :: Poly) :: Type where
  Dir ('MonoI i o) = i

-- | The Dirichlet (parallel) product of monomial interfaces:
-- @'PTensor' (Mono i o) (Mono j p) = Mono (i, j) (o, p)@.
--
-- Both interfaces fire together: positions pair and directions pair. There
-- is no choice ('Either') reading; a choice of interface is not a monomial.
type family PTensor (p :: Poly) (q :: Poly) :: Poly where
  PTensor ('MonoI i o) ('MonoI j p) = 'MonoI (i, j) (o, p)

-- | A monomial value: a chosen position @o@ together with an assignment of
-- every direction @i@ into @x@.
data Eval (p :: Poly) (x :: Type) where
  EM :: o -> (i -> x) -> Eval ('MonoI i o) x

instance Functor (Eval p) where
  fmap f (EM o k) = EM o (f . k)

-- $monomial-values
--
-- A value of @Mono i o@ at @x@ is a position together with a function out of
-- the direction set; @'fmap'@ acts on the result.
--
-- >>> case EM 5 (\d -> d + 1) :: Eval (Mono Int Int) Int of EM o k -> (o, k 3)
-- (5,4)
--
-- >>> case fmap (* 2) (EM 5 (\d -> d + 1) :: Eval (Mono Int Int) Int) of EM o k -> (o, k 3)
-- (5,8)

-- | The Dirichlet tensor is derived from the Mono pair, not primitive:
-- @'Eval' ('PTensor' (Mono i o) (Mono j p)) x@ and
-- @'Eval' (Mono (i, j) (o, p)) x@ are the same type, so the canonical
-- isomorphism in both directions is 'id'.
tensorMono :: Eval (PTensor (Mono i o) (Mono j p)) x -> Eval (Mono (i, j) (o, p)) x
tensorMono = id

-- $dirichlet-tensor
--
-- Pairing two monomial interfaces is the product of positions and the
-- product of directions: both heads fire on the same value.
--
-- >>> let v = EM ((), "o") (\(d, c) -> show d ++ [c]) :: Eval (PTensor (Mono Int ()) (Mono Char String)) String
-- >>> case tensorMono v of EM p k -> (p, k (2, 'a'))
-- (((),"o"),"2a")
--
-- A Moore machine on a two-head tensor consumes a pair of directions and
-- emits a pair of positions.
--
-- >>> let twoHead = Channel (\((s1, s2), (d1, d2)) -> (s1 + d1, s2 + d2)) (\(s1, s2) -> ((), (s1, s2))) :: MooreP (,) (Int, Int) (->) (PTensor (Mono Int Int) (Mono Int Int))
-- >>> case moorePAsEval twoHead (1, 10) of EM o k -> (o, k (2, 3))
-- ((1,10),(3,13))

-- | A Moore machine on a polynomial interface.
type MooreP t ch arr (p :: Poly) = Moore t ch arr (Dir p) (Pos p)

-- | Read a polynomial Moore machine as one position-indexed transition. Emit
-- supplies the forward position; commit supplies the backward direction map.
--
-- >>> let m = Channel (\(n, d) -> n + d) (\n -> ((), show n)) :: MooreP (,) Int (->) (Mono Int String)
-- >>> case moorePAsEval m 40 of EM o k -> (o, k 2)
-- ("40",42)
-- >>> let Channel c e = evalAsMooreP (moorePAsEval m)
-- >>> (c (40, 2), e 40)
-- (42,((),"40"))
moorePAsEval :: MooreP (,) ch (->) (Mono i o) -> ch -> Eval (Mono i o) ch
moorePAsEval (Channel c e) ch = EM (snd (e ch)) (\d -> c (ch, d))

-- | Rebuild the independent Moore legs from a polynomial transition.
evalAsMooreP :: (ch -> Eval (Mono i o) ch) -> MooreP (,) ch (->) (Mono i o)
evalAsMooreP f =
  Channel
    (\(ch, d) -> case f ch of EM _ k -> k d)
    (\ch -> ((), case f ch of EM o _ -> o))

-- $moore-roundtrip
--
-- The conversion preserves both legs: emit is the position and commit is the
-- direction-indexed map. Non-identity update and output maps catch a stub.

-- | Convert cell commit and output functions to a monomial evaluation.
--
-- >>> let step (s, d) = s + d; out s = show s
-- >>> case cellAsEval step out 7 of EM o k -> (o, k 3)
-- ("7",10)
cellAsEval :: ((s, i) -> s) -> (s -> o) -> s -> Eval (Mono i o) s
cellAsEval k o s = EM (o s) (\i -> k (s, i))

-- | Recover cell commit and output functions from a monomial evaluation.
--
-- >>> let cell s = EM ("cell:" <> show s) (\d -> s * s - d) :: Eval (Mono Int String) Int
-- >>> let (step, out) = evalAsCell cell in (step (4, 1), out 4)
-- (15,"cell:4")
evalAsCell :: (s -> Eval (Mono i o) s) -> ((s, i) -> s, s -> o)
evalAsCell f =
  ( \(s, i) -> case f s of EM _ k -> k i,
    \s -> case f s of EM o _ -> o
  )

-- | A point-dependent lens from @s@ with directions @t@ to @a@ with
-- directions @b@, as the pair @(get :: s -> a, put :: s -> b -> t)@.
--
-- Equivalently, the monomial lens from the state interface @Mono t s@ to
-- the target interface @Mono b a@. The directions are the update channels:
-- consuming a @b@ produces a new @t@.
newtype Lens s t a b = Lens (s -> a, s -> b -> t)

-- | The general point-dependent lens.
--
-- >>> let l = lens show (\n d -> n + d) :: Lens Int Int String Int
-- >>> let (v, put) = applyLens l 40 in (v, put 2)
-- ("40",42)
lens :: (s -> a) -> (s -> b -> t) -> Lens s t a b
lens get put = Lens (get, put)

-- | The uniform lens case: the backward map is independent of the source
-- position.
--
-- >>> let l = uniformLens (+ 1) (subtract 1) :: Lens Int Int Int Int
-- >>> let (v, put) = applyLens l 5 in (v, put 6)
-- (6,5)
uniformLens :: (s -> a) -> (b -> t) -> Lens s t a b
uniformLens get put = Lens (get, \_ -> put)

-- | Apply a lens: @(get, put)@.
applyLens :: Lens s t a b -> s -> (a, b -> t)
applyLens (Lens (get, put)) s = (get s, put s)

-- | Compose lenses: @'composeLens' g f@ runs @f@ then @g@. The backward
-- pass threads through both puts.
--
-- >>> let f = lens (* 2) (\s d -> s + d) :: Lens Int Int Int Int
-- >>> let g = lens (+ 3) (\a b -> a * b) :: Lens Int Int Int Int
-- >>> let (v, put) = applyLens (composeLens g f) 4 in (v, put 2)
-- (11,20)
composeLens :: Lens a b c d -> Lens s t a b -> Lens s t c d
composeLens (Lens (gc, pc)) (Lens (ga, pa)) =
  Lens (gc . ga, \s d -> pa s (pc (ga s) d))

-- $lenses
--
-- A lens is a pair, so composition is plain function composition on the
-- forward leg and a two-put thread on the backward leg. 'composeLens' @g f@
-- is the categorical @g . f@.

-- $universal-pairing
--
-- A Moore on @Mono i o@ at state @s@ is the lens @'Lens' s s o i@
-- (@observe = get@, @commit = put@); its partnering Mealy is
-- @'Lens' (t, o) t i ()@. One closed step is 'applyLens' on both, with no
-- internal hom, curry or Mealy object inside Poly:
--
-- >>> let moore = lens (\s -> s * 10) (\s i -> s + i) :: Lens Int Int Int Int
-- >>> let partner = lens (\(t, o) -> o + t) (\(t, o) _ -> t + 1) :: Lens (Int, Int) Int Int ()
-- >>> let close (s, t) = let (o, commit) = applyLens moore s; (i, next) = applyLens partner (t, o) in (commit i, next ())
-- >>> close (1, 2)
-- (13,3)
