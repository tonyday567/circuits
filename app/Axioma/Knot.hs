-- | Knot oracles: the free traced syntax's composite spends and its normal form.
--
-- The free layer in "Circuit.Knot" spends the ladder from "Circuit.Trace":
-- free strength slides a loop wire out and back, 'superpose' fuses two traced
-- bodies into one knot, and 'Knot' is the one-knot normal form. These are
-- execution agreements on that layer; the ladder's own laws and their base
-- instances stay in "Axioma.Traced".
module Axioma.Knot
  ( knotTopic,
  )
where

import Axioma.Run (runAxiomRow)
import Circuit.Axioma.Test (Axiom, assert)
import Circuit.Bimonoid (SigMerge (..))
import Circuit.Category (Category (..))
import Circuit.Knot (FreeTrace, Knot (..), superpose)
import Circuit.Net (Net)
import Circuit.Syntax (Layer (..), Syntax (..), eval, (:+:) (..))
import Circuit.Tensor (SemiTensor (..), Tensor)
import Circuit.Trace (Strength (..), Trace (..))
import Prelude hiding (id, (.))

-- * Composite spends of the free layer

--
-- Equations observed at selected witnesses:
--

-- * free strength: @eval (strength t) = strength (eval t)@.

-- * superposition: @eval (superpose x y) = eval (tensor x y)@.

--
-- These are coherence conditions on the free and tensor constructions, not
-- additional base-instance laws.

-- | Free-strength outerSwap placement at 'Either'
-- ('Circuit.Knot' strength, @SigTrace@ clause).  The body is slid out,
-- strengthened, and slid back: @trace (Lift outerSwap .> strength body .>
-- Lift outerSwap)@.  This oracle pins the placement against evaluating first
-- and strengthening at the base.
--
-- Mutation question: drop the outerSwaps in the clause and @eval (strength t)
-- (Right 3)@ exits @Left 3@ instead of @Right 42@ — the fresh payload is
-- wired straight into the loop channel, so the placements genuinely
-- differ.  @eval t 3 == 42@ pins the loop body itself, so a body mutation
-- is caught there and not attributed to the outerSwaps.
traceEitherStrengthOk :: Bool
traceEitherStrengthOk =
  let f :: Either Int Int -> Either Int Int
      f (Right n) = Left n
      f (Left 0) = Right 42
      f (Left n) = Left (n - 1)
      t :: FreeTrace Either (->) Int Int
      t = trace (Lift f)
      leftOnly = Left 5 :: Either Int Int
      payload = Right 3 :: Either Int Int
   in eval t 3 == 42
        && eval (strength t) leftOnly == strength (eval t) leftOnly
        && eval (strength t) payload == strength (eval t) payload

-- | Superpose fusion against the lawful independent-evaluation fallback
-- on the 'Either' tensor. The fused form spends assoc / outerSwap / strength
-- to merge two traces into one loop; the lawful 'Tensor'
-- ('Circuit.Knot') fallback evaluates each branch independently. The two
-- loops use distinct transitions and exit values (countdown to @100@ versus
-- count-up to @200@), and the assertion checks both concrete branch results
-- and agreement with the independent 'tensor', so a swapped pre/post scaffold
-- or exchanged loop is observable.
superposeEitherFusionOk :: Bool
superposeEitherFusionOk =
  let stepX :: Either Int Int -> Either Int Int
      stepX (Right n) = Left n
      stepX (Left 0) = Right 100
      stepX (Left n) = Left (n - 1)
      stepY :: Either Int Int -> Either Int Int
      stepY (Right n) = Left n
      stepY (Left 5) = Right 200
      stepY (Left n) = Left (n + 1)
      x, y :: FreeTrace Either (->) Int Int
      x = trace (Lift stepX)
      y = trace (Lift stepY)
      fallback :: Either Int Int -> Either Int Int
      fallback = tensor (eval x) (eval y)
      fused = eval (superpose x y)
   in eval x 3 == 100
        && eval y 5 == 200
        && fused (Left 3) == Left 100
        && fused (Right 5) == Right 200
        && fused (Left 3) == fallback (Left 3)
        && fused (Right 5) == fallback (Right 5)

-- | Asymmetric superpose: one loop plus one plain arrow, in both orders.
-- The countdown loop and the distinct plain arrow pin concrete branch
-- results and agreement with independent 'tensor' evaluation for the
-- Knot/Arr and Arr/Knot shapes.
superposeAsymmetricOk :: Bool
superposeAsymmetricOk =
  let stepX :: Either Int Int -> Either Int Int
      stepX (Right n) = Left n
      stepX (Left 0) = Right 100
      stepX (Left n) = Left (n - 1)
      knotX :: FreeTrace Either (->) Int Int
      knotX = trace (Lift stepX)
      arrY :: FreeTrace Either (->) Int Int
      arrY = Lift (\n -> n * 10 + 7)
      knotArr = eval (superpose knotX arrY)
      arrKnot = eval (superpose arrY knotX)
      fallbackKnotArr = eval (tensor knotX arrY)
      fallbackArrKnot = eval (tensor arrY knotX)
   in knotArr (Left 3) == Left 100
        && knotArr (Right 5) == Right 57
        && knotArr (Left 3) == fallbackKnotArr (Left 3)
        && knotArr (Right 5) == fallbackKnotArr (Right 5)
        && arrKnot (Left 3) == Left 37
        && arrKnot (Right 5) == Right 100
        && arrKnot (Left 3) == fallbackArrKnot (Left 3)
        && arrKnot (Right 5) == fallbackArrKnot (Right 5)

-- | Superpose normalisation, extensional half: a composed input
-- (@trace f . Lift g@) is one 'Knot' after normalisation and must agree
-- with the lawful independent evaluation — the surviving doctest pins
-- only the structural @"fused"@ tag.
superposeComposedOk :: Bool
superposeComposedOk =
  let k1 :: ([Int], Int) -> ([Int], [Int])
      k1 (ns, x) = (1 : ns, take 3 ns ++ [x])
      composed :: FreeTrace (,) (->) Int [Int]
      composed = trace (Lift k1) . Lift (+ 100)
      other :: FreeTrace (,) (->) Int Int
      other = Lift (* 2)
      fused :: (Int, Int) -> ([Int], Int)
      fused = eval (superpose composed other)
      independent :: (Int, Int) -> ([Int], Int)
      independent = eval (tensor composed other)
   in fused (3, 4) == independent (3, 4)

-- | Value-level 'Knot' category fusion: composing two productive stream knots
-- fuses their channels into one knot, and running the fused knot matches the
-- intended sequential traces. The two bodies use their own recursive stream
-- channel, so a mis-paired fused channel changes the observed prefix.
knotFusionOk :: Bool
knotFusionOk =
  let g :: Knot (,) (->) Int [Int]
      g = Knot (\ ~(xs, x) -> (x : xs, take 3 xs))
      f :: Knot (,) (->) [Int] [Int]
      f = Knot (\ ~(ys, xs) -> (sum xs : ys, take 2 (map (+ 1) ys)))
      fused = run (f . g) :: Int -> [Int]
      sequential x = run f (run g x)
      expected = [22, 22]
   in fused 7 == expected
        && sequential 7 == expected
        && all (\x -> fused x == sequential x) [0, 3, 7, -2]

compositeAxioms :: [Axiom]
compositeAxioms =
  [ assert "FreeTrace Either strength: eval-then-strengthen == strengthen-then-eval" traceEitherStrengthOk,
    assert "superpose fusion agrees with independent tensor on distinct Either loops" superposeEitherFusionOk,
    assert "superpose fusion agrees with independent tensor for Knot/Arr and Arr/Knot" superposeAsymmetricOk,
    assert "superpose composed shape agrees with independent evaluation" superposeComposedOk,
    assert "Knot category fusion agrees with sequential traces on productive channels" knotFusionOk
  ]

-- * Runner agreement

--
-- One terminating tail loop, spelled four ways: @trace (either down down) =
-- run knot = eval netLoop@ pointwise. This is an execution agreement, not a
-- traced-category class law.

-- | One terminating tail loop through 'Trace', 'Knot', and Net's traced
-- codiagonal. Zero covers immediate exit; five requires feedback. An early
-- exit or an under-iterating step in any one spelling breaks agreement with
-- the other two and with the expected answer.
--
-- The Net leg runs the @SigMerge@ join and the 'Circuit.Knot.SigTrace' node
-- through @eval@. It agrees because @merge @Either@ is tag dispatch, so both
-- of its legs carry the same function: this leg pins the join-and-trace
-- plumbing, and the join's wiring is indistinguishable at 'Either'.
tailLoopAgreementOk :: Bool
tailLoopAgreementOk =
  let down :: Int -> Either Int Int
      down n = if n <= 0 then Right n else Left (n - 1)
      knot :: Knot Either (->) Int Int
      knot = Knot (either down down)
      netBody :: Net Either (->) (Either Int Int) (Either Int Int)
      netBody = Lift down . Oper (R (R (R (R (R (L SigMerge))))))
      netLoop :: FreeTrace Either (->) Int Int
      netLoop = trace (Lift (run netBody))
      answers n = (trace (either down down) n, run knot n, eval netLoop n)
   in all (\n -> answers n == (0, 0, 0)) [0 .. 5]

knotRunnerAxioms :: [Axiom]
knotRunnerAxioms =
  [ assert "Trace, Knot, and Net traced codiagonal agree on one tail loop" tailLoopAgreementOk
  ]

knotTopic :: IO [Bool]
knotTopic = do
  putStrLn "Knot oracles: free strength, superposition, and the one-knot normal form"
  mapM runAxiomRow $
    compositeAxioms
      <> knotRunnerAxioms
