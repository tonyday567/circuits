-- | SemiTensor oracles: 'Const', the forgetful semigroupoidal tensor, at
-- @(->)@, and the 'Distributive' laws at @(,)@ over 'Either'.
--
-- The positive witnesses run: 'tensor' functoriality at 'Const' on named,
-- payload-carrying values with distinct payload types — a leg swap is a
-- type error here; the 'Assoc' round trip on
-- a heterogeneously nested payload; and a 'Circuit.Channel.Poles'
-- channel built into a 'Const' machine, where the write leg is the
-- absorb and the run commits from the input alone.
--
-- The negative half cannot be a runtime witness, and none is faked: there
-- is no right unitor at 'Const' — a tryUnitr would have to inhabit
-- @Const ch (Unit Const) -> ch@, eliminating a phantom unit by
-- manufacturing a payload from nothing, and the type does not even form,
-- since 'Unit' has no 'Const' case. There is no braid either — a payload
-- cannot be swapped with a phantom. The left unitor alone would be free
-- (@unitl (Const x) = x@), but one unitor is not a unit, so 'Const'
-- receives 'SemiTensor' and 'Assoc' instances only, never 'Unital',
-- 'Tensor', or 'Symmetric'.
module Axioma.SemiTensor
  ( semiTensorTopic,
  )
where

import Circuit.Axioma.Test (Axiom, Verbosity (..), assert, checkAxiom)
import Circuit.Category (K (..), id, runK, (.))
import Circuit.Channel (Channel (..), Poles, Step (..), bodyAsStep)
import Circuit.Syntax (eval)
import Circuit.Tensor (Const (..), ConstInject (..), Distributive (..), SemiTensor (..))
import Circuit.Trace (FreeTrace)
import Circuit.Traced (Assoc (..))
import Control.Monad (when)
import Data.Functor.Identity (Identity (..), runIdentity)
import Prelude hiding (id, read, (.))

-- | A named 'Const' value for the functoriality witnesses: phantom
-- 'Char', payload 'String' — the types differ, so a tensor that maps the
-- payload with the first arrow does not typecheck here.
namedC :: Const Char String
namedC = Const "payload"

-- | tensor id id runs as the identity on the named value.
tryTensorIdConst :: Bool
tryTensorIdConst = tensor id id namedC == namedC

-- | tensor (f2 . f1) (g2 . g1) runs as tensor f2 g2 . tensor f1 g1, with
-- f on the phantom leg and g on the payload leg. An implementation that
-- wired the payload to the first arrow is a type error, not a silent
-- swap: the payload is Int, the first arrow is Char -> Char.
tryTensorComposeConst :: Bool
tryTensorComposeConst =
  tensor (f2 . f1) (g2 . g1) v == (tensor f2 g2 . tensor f1 g1) v
  where
    v = Const 7 :: Const Char Int
    f1 :: Char -> Char
    f1 = succ
    f2 :: Char -> Char
    f2 = pred
    g1 :: Int -> Int
    g1 = (+ 1)
    g2 :: Int -> String
    g2 = show

-- | Round trip through the 'Const' associator on a heterogeneously nested
-- payload, (Int, String). The payload is pinned: an associator that
-- touched the payload would have to re-nest the pair.
tryAssocRoundTripConst :: Bool
tryAssocRoundTripConst =
  assoc' (assoc v) == v && assoc (assoc' w) == w
  where
    v = Const (7, "seven") :: Const (Const Bool Int) (Int, String)
    w = Const (Const (7, "seven")) :: Const Char (Const Bool (Int, String))

-- | A 'Poles' write/read pair built into a 'Const' machine:
-- @tensor j o@ — 'Const' discards its left arrow, so the write leg is
-- the absorb and the run commits from the input alone: feeding the
-- written channel value through reproduces 'bodyAsStep'.
tryPolesAbsorbConst :: Bool
tryPolesAbsorbConst =
  case p of
    Channel j o ->
      payload (tensor j o (Const (j (Const "abc"))))
        == case bodyAsStep p of
          Step f -> f (Const "abc")
  where
    p :: Poles Int (->) String Int
    p = Channel (length . payload) (Const . (+ 1))

-- * Distributivity

-- | Exact-oracle range for the distributor round trips.
smallRange :: [Int]
smallRange = [-2 .. 2]

-- | Left distributor round-trip.  The iso @(a, b + c) ≅ (a,b) + (a,c)@ is
-- its own inverse up to the class methods.  The doctests cover forward
-- application only; this pins cancellation, so a @distl'@ with swapped
-- 'Left'/'Right' recovery — self-consistent on every forward doctest — is
-- caught.  The sum side is heterogeneous ('Char' vs 'Bool'), so a
-- recovery swap is observable.
distlRoundTripOk :: Bool
distlRoundTripOk =
  let spaceIn = [(n, e) | n <- smallRange, e <- [Left 'a' :: Either Char Bool, Right False, Right True]]
      spaceOut =
        [Left (n, c) | n <- smallRange, c <- ['a' .. 'c']]
          <> [Right (n, b) | n <- smallRange, b <- [False, True]]
      fwd = distl :: (Int, Either Char Bool) -> Either (Int, Char) (Int, Bool)
      bwd = distl' :: Either (Int, Char) (Int, Bool) -> (Int, Either Char Bool)
   in all (\x -> bwd (fwd x) == x) spaceIn
        && all (\y -> fwd (bwd y) == y) spaceOut

-- | Right distributor round-trip, same witness shape.
distrRoundTripOk :: Bool
distrRoundTripOk =
  let spaceIn = [(e, n) | e <- [Left 'a' :: Either Char Bool, Right False, Right True], n <- smallRange]
      spaceOut =
        [Left (c, n) | c <- ['a' .. 'c'], n <- smallRange]
          <> [Right (b, n) | b <- [False, True], n <- smallRange]
      fwd = distr :: (Either Char Bool, Int) -> Either (Char, Int) (Bool, Int)
      bwd = distr' :: Either (Char, Int) (Bool, Int) -> (Either Char Bool, Int)
   in all (\x -> bwd (fwd x) == x) spaceIn
        && all (\y -> fwd (bwd y) == y) spaceOut

-- | 'ConstInject' injects a payload into the phantom @Const@ grammar at each
-- built-in arrow: functions, @K Identity@, and the FreeTrace lift.
constInjectOk :: Bool
constInjectOk =
  payload (constIn (5 :: Int) :: Const () Int) == 5
    && payload (runIdentity (runK (constIn :: K Identity Int (Const () Int)) 5)) == 5
    && payload (eval (constIn :: FreeTrace (,) (->) Int (Const () Int)) 5) == 5

semiTensorAxioms :: [Axiom]
semiTensorAxioms =
  [ assert "semitensor Const: tensor id id is the identity on a named value" tryTensorIdConst,
    assert "semitensor Const: tensor (f . g) (h . k) is composition; a leg swap is ill-typed here" tryTensorComposeConst,
    assert "assoc Const: round trip pins the heterogeneous payload" tryAssocRoundTripConst,
    assert "poles at Const: the write leg is the absorb, commit from the input alone" tryPolesAbsorbConst,
    assert "Distributive distl round-trip" distlRoundTripOk,
    assert "Distributive distr round-trip" distrRoundTripOk,
    assert "ConstInject injects at (->), K Identity, and FreeTrace" constInjectOk
  ]

semiTensorTopic :: Verbosity -> IO [Bool]
semiTensorTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "SemiTensor oracles"
  mapM (checkAxiom verbosity) semiTensorAxioms
