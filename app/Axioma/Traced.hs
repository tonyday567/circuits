-- | Traced oracles: the 'Circuit.Traced' structural ladder at the base
-- arrows @(,)@, 'Either', @K m@, and @Op arr@, plus the composite spends of
-- that ladder in the free 'Circuit.Trace' strength and 'Circuit.Tensor'
-- superposition.
--
-- Coverage is pointwise at named witnesses for each base-instance law and
-- coherence check, plus runner-agreement checks for 'trace', 'Knot', and the
-- tape runner. Every check is named for the behaviour it pins; see the
-- per-block notes above each witness.
module Axioma.Traced
  ( tracedTopic,

    -- * Reusable law predicates
    thesePresence,
    pairOuterSwapInvolution,
    eitherOuterSwapInvolution,
    kIdentityOuterSwapInvolution,
    opOuterSwapInvolution,
    theseOuterSwapInvolution,
    pairOuterSwapDecomposition,
    eitherOuterSwapDecomposition,
    pairBraidInvolution,
    eitherBraidInvolution,
    theseBraidInvolution,
    kIdentityBraidInvolution,
    pairInnerSwapInvolution,
    eitherInnerSwapInvolution,
    theseInnerSwapInvolution,
    pairInnerSwapDecomposition,
    eitherInnerSwapDecomposition,
    theseInnerSwapDecomposition,
    eitherAssocRoundTrip,
    eitherAssocRoundTrip',
    theseAssocRoundTrip,
    theseAssocRoundTrip',
    pairAssocRoundTrip,
    strengthCoherence,
  )
where

import Axioma.Run (runAxiomRow)
import Circuit.Axioma.Test (Axiom, assert, assertIO, axiom)
import Circuit.Bimonoid (SigMerge (..))
import Circuit.Category (K (..), Op (..), id, runK, runOp, (.), (.>))
import Circuit.Channel (Channel (..), Moore, foldM, scanM)
import Circuit.Net (Net)
import Circuit.Syntax (Layer (..), Syntax (..), eval, (:+:) (..))
import Circuit.Tensor (Const (..), SemiTensor (..), Symmetric (..), Tensor, Unital (..), innerSwap)
import Circuit.Trace (FreeTrace, Knot (..), superpose)
import Circuit.Traced (Assoc (..), OuterSwap (..), Strength (..), Trace (..))
import Data.Bifunctor (first)
import Data.Functor.Identity (Identity (..), runIdentity)
import Data.IORef (modifyIORef', newIORef, readIORef)
import Data.Maybe (isNothing)
import Data.These (These (..))
import Data.Void (Void, absurd)
import Prelude hiding (id, (.))

-- * Channel outerSwap witnesses

--
-- Involution has direct witnesses at (,), Either, These, K Identity, and Op.
-- Decomposition is witnessed only at (,) and Either. Presence preservation and
-- agreement with the derived These reference are implementation oracles, not
-- further class equations.

thesePresenceInput :: These a (These b c) -> (Bool, Bool, Bool)
thesePresenceInput = \case
  This _ -> (True, False, False)
  That (This _) -> (False, True, False)
  That (That _) -> (False, False, True)
  That (These _ _) -> (False, True, True)
  These _ (This _) -> (True, True, False)
  These _ (That _) -> (True, False, True)
  These _ (These _ _) -> (True, True, True)

thesePresenceOutput :: These a (These b c) -> (Bool, Bool, Bool)
thesePresenceOutput = \case
  This _ -> (False, True, False)
  That (This _) -> (True, False, False)
  That (That _) -> (False, False, True)
  That (These _ _) -> (True, False, True)
  These _ (This _) -> (True, True, False)
  These _ (That _) -> (False, True, True)
  These _ (These _ _) -> (True, True, True)

thesePresence :: These a (These b c) -> Bool
thesePresence a = thesePresenceInput a == thesePresenceOutput (outerSwap a)

pairOuterSwapInvolution :: (Eq a, Eq b, Eq c) => (a, (b, c)) -> Bool
pairOuterSwapInvolution a = (outerSwap . outerSwap) a == a

eitherOuterSwapInvolution :: (Eq a, Eq b, Eq c) => Either a (Either b c) -> Bool
eitherOuterSwapInvolution a = (outerSwap . outerSwap) a == a

kIdentityOuterSwapInvolution :: (Eq a, Eq b, Eq c) => (a, (b, c)) -> Bool
kIdentityOuterSwapInvolution a = runIdentity (runK (outerSwap . outerSwap) a) == a

opSwapTwice :: Op (->) (a, (b, c)) (a, (b, c))
opSwapTwice = outerSwap . outerSwap

opOuterSwapInvolution :: (Eq a, Eq b, Eq c) => (a, (b, c)) -> Bool
opOuterSwapInvolution a = runOp opSwapTwice a == a

theseOuterSwapInvolution :: (Eq a, Eq b, Eq c) => These a (These b c) -> Bool
theseOuterSwapInvolution a = (outerSwap . outerSwap) a == a

pairOuterSwapDecomposition :: (Eq a, Eq b, Eq c) => (a, (b, c)) -> Bool
pairOuterSwapDecomposition a = (assoc' .> tensor braid id .> assoc) a == outerSwap a

eitherOuterSwapDecomposition :: (Eq a, Eq b, Eq c) => Either a (Either b c) -> Bool
eitherOuterSwapDecomposition a = (assoc' .> tensor braid id .> assoc) a == outerSwap a

outerSwapAxioms :: [Axiom]
outerSwapAxioms =
  [ axiom
      "presence"
      "These outerSwap preserves presence on all 7 cases"
      thesePresence
      [ This 'a',
        That (This 'b'),
        That (That 'c'),
        That (These 'b' 'c'),
        These 'a' (This 'b'),
        These 'a' (That 'c'),
        These 'a' (These 'b' 'c')
      ],
    axiom "involution" "outerSwap . outerSwap == id at (,)" pairOuterSwapInvolution [(1, (2, 3)) :: (Int, (Int, Int))],
    axiom
      "involution"
      "outerSwap . outerSwap == id at Either"
      eitherOuterSwapInvolution
      [Left (1 :: Int), Right (Left True), Right (Right 'c')],
    axiom "involution" "outerSwap . outerSwap == id at K Identity" kIdentityOuterSwapInvolution [(1, (2, 3)) :: (Int, (Int, Int))],
    axiom "involution" "outerSwap . outerSwap == id at Op" opOuterSwapInvolution [(1, (2, 3)) :: (Int, (Int, Int))],
    axiom "involution" "outerSwap . outerSwap == id at These" theseOuterSwapInvolution [These 'a' (These 'b' 'c' :: These Char Char)],
    axiom
      "decomposition"
      "outerSwap = assoc' . tensor braid id . assoc at (,)"
      pairOuterSwapDecomposition
      [(1, (2, 3)) :: (Int, (Int, Int)), (0, (5, 7))],
    axiom
      "decomposition"
      "outerSwap = assoc' . tensor braid id . assoc at Either"
      eitherOuterSwapDecomposition
      [Left (1 :: Int), Right (Left True), Right (Right 'c')]
  ]

-- * Braid

--
-- Witnessed below: involution at (,), Either, These, and K Identity;
-- naturality at (,), Either, and These; and both hexagons at (,). No Either
-- or These hexagon witnesses are provided. The derived These reference pins
-- braid's routing independently of these round-trip witnesses.

pairBraidInvolution :: (Eq a, Eq b) => (a, b) -> Bool
pairBraidInvolution a = (braid . braid) a == a

eitherBraidInvolution :: (Eq a, Eq b) => Either a b -> Bool
eitherBraidInvolution a = (braid . braid) a == a

theseBraidInvolution :: (Eq a, Eq b) => These a b -> Bool
theseBraidInvolution a = (braid . braid) a == a

kIdentityBraidInvolution :: (Eq a, Eq b) => (a, b) -> Bool
kIdentityBraidInvolution a = runIdentity (runK (braid . braid) a) == a

braidAxioms :: [Axiom]
braidAxioms =
  [ axiom "involution" "braid . braid == id at (,)" pairBraidInvolution [(1, 2) :: (Int, Int), (3, 5)],
    axiom "involution" "braid . braid == id at Either" eitherBraidInvolution [Left (1 :: Int), Right 'c'],
    axiom "involution" "braid . braid == id at These" theseBraidInvolution [This 1, That 'a', These (1 :: Int) 'a'],
    axiom "involution" "braid . braid == id at K Identity" kIdentityBraidInvolution [(1, 2) :: (Int, Int)]
  ]

-- * Derived innerSwap

--
-- innerSwap is derived API, not a class method. Its involution is a theorem of
-- the structural equations rather than another instance obligation. Involution
-- and decomposition are witnessed at (,), Either, and These; there is no K
-- witness.

pairInnerSwapInvolution :: (Eq a, Eq b, Eq c) => ((a, b), c) -> Bool
pairInnerSwapInvolution a = (innerSwap . innerSwap) a == a

eitherInnerSwapInvolution :: (Eq a, Eq b, Eq c) => Either (Either a b) c -> Bool
eitherInnerSwapInvolution a = (innerSwap . innerSwap) a == a

theseInnerSwapInvolution :: (Eq a, Eq b, Eq c) => These (These a b) c -> Bool
theseInnerSwapInvolution a = (innerSwap . innerSwap) a == a

pairInnerSwapDecomposition :: (Eq a, Eq b, Eq c) => ((a, b), c) -> Bool
pairInnerSwapDecomposition a = (assoc .> strength braid .> assoc') a == innerSwap a

eitherInnerSwapDecomposition :: (Eq a, Eq b, Eq c) => Either (Either a b) c -> Bool
eitherInnerSwapDecomposition a = (assoc .> strength braid .> assoc') a == innerSwap a

theseInnerSwapDecomposition :: (Eq a, Eq b, Eq c) => These (These a b) c -> Bool
theseInnerSwapDecomposition a = (assoc .> strength braid .> assoc') a == innerSwap a

innerSwapAxioms :: [Axiom]
innerSwapAxioms =
  [ axiom "involution" "innerSwap . innerSwap == id at (,)" pairInnerSwapInvolution [((1, 2), 3) :: ((Int, Int), Int)],
    axiom
      "involution"
      "innerSwap . innerSwap == id at Either"
      eitherInnerSwapInvolution
      [Left (Left (1 :: Int)), Left (Right True), Right 'c'],
    axiom
      "involution"
      "innerSwap . innerSwap == id at These on all seven shapes"
      theseInnerSwapInvolution
      [ This (This 'a'),
        This (That True),
        This (These 'a' True),
        That (1 :: Int),
        These (This 'a') 1,
        These (That True) 1,
        These (These 'a' True) 1
      ],
    axiom
      "decomposition"
      "innerSwap = assoc . strength braid . assoc' at (,)"
      pairInnerSwapDecomposition
      [((1, 2), 3) :: ((Int, Int), Int), ((0, 5), 7)],
    axiom
      "decomposition"
      "innerSwap = assoc . strength braid . assoc' at Either"
      eitherInnerSwapDecomposition
      [Left (Left (1 :: Int)), Left (Right True), Right 'c'],
    axiom
      "decomposition"
      "innerSwap = assoc . strength braid . assoc' at These on all seven shapes"
      theseInnerSwapDecomposition
      [ This (This 'a'),
        This (That True),
        This (These 'a' True),
        That (1 :: Int),
        These (This 'a') 1,
        These (That True) 1,
        These (These 'a' True) 1
      ]
  ]

-- * Associator

--
-- Witnessed below: inverse directions at (,), Either (both directions), and
-- These (both directions); assoc naturality at (,) and Either; and the pair
-- pentagon. No direct associator round-trip witnesses are provided at K or Op,
-- and no These/K/Op assoc-naturality or pentagon witnesses are provided; the
-- derived These reference pins full constructor-space routing.

eitherAssocRoundTrip :: (Eq a, Eq b, Eq c) => Either (Either a b) c -> Bool
eitherAssocRoundTrip a = (assoc' . assoc) a == a

eitherAssocRoundTrip' :: (Eq a, Eq b, Eq c) => Either a (Either b c) -> Bool
eitherAssocRoundTrip' a = (assoc . assoc') a == a

theseAssocRoundTrip :: (Eq a, Eq b, Eq c) => These (These a b) c -> Bool
theseAssocRoundTrip a = (assoc' . assoc) a == a

theseAssocRoundTrip' :: (Eq a, Eq b, Eq c) => These a (These b c) -> Bool
theseAssocRoundTrip' a = (assoc . assoc') a == a

pairAssocRoundTrip :: (Eq a, Eq b, Eq c) => (a, (b, c)) -> Bool
pairAssocRoundTrip a = (assoc . assoc') a == a

assocAxioms :: [Axiom]
assocAxioms =
  [ axiom
      "inverses"
      "assoc' . assoc == id at Either"
      eitherAssocRoundTrip
      [Left (Left (1 :: Int)), Left (Right True), Right 'c'],
    axiom
      "inverses"
      "assoc . assoc' == id at Either"
      eitherAssocRoundTrip'
      [Left (1 :: Int), Right (Left True), Right (Right 'c')],
    axiom
      "inverses"
      "assoc' . assoc == id at These on all seven shapes"
      theseAssocRoundTrip
      [ This (This 'a'),
        This (That True),
        This (These 'a' True),
        That (1 :: Int),
        These (This 'a') 1,
        These (That True) 1,
        These (These 'a' True) 1
      ],
    axiom
      "inverses"
      "assoc . assoc' == id at These on all seven shapes"
      theseAssocRoundTrip'
      [ This 'a',
        That (This True),
        That (That (1 :: Int)),
        That (These True 1),
        These 'a' (This True),
        These 'a' (That 1),
        These 'a' (These True 1)
      ],
    axiom "inverses" "assoc . assoc' == id at (,)" pairAssocRoundTrip [(1, (2, 3)) :: (Int, (Int, Int))]
  ]

-- * Composite spends of the base ladder

--
-- Equations observed at selected witnesses:
--

-- * free strength: @eval (strength t) = strength (eval t)@.

-- * superposition: @eval (superpose x y) = eval (tensor x y)@.

--
-- These are coherence conditions on the free and tensor constructions, not
-- additional base-instance laws.

-- | Free-strength outerSwap placement at 'Either'
-- ('Circuit.Trace' strength, @SigTrace@ clause).  The body is slid out,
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
-- ('Circuit.Trace') fallback evaluates each branch independently. The two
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

-- * Cross-class coherence

--
-- This identifies the structural strength with the morphism-level tensor in
-- each witnessed base category. It is separate from outerSwap decomposition
-- and from the free-strength equation above.

strengthCoherence :: forall t a. (Strength t (->), SemiTensor t (->), Eq (t a Int)) => t a Int -> Bool
strengthCoherence a = strength ((+ 1) :: Int -> Int) a == tensor id ((+ 1) :: Int -> Int) a

strengthAxioms :: [Axiom]
strengthAxioms =
  [ axiom
      "coherence"
      "strength f = tensor id f at (,)"
      (strengthCoherence @(,))
      ([(s, x) | s <- [-2 .. 2], x <- [-2 .. 2]] :: [(Int, Int)]),
    axiom
      "coherence"
      "strength f = tensor id f at Either"
      (strengthCoherence @Either)
      [Left 'a', Right 0, Right 1, Left 'b'],
    axiom
      "coherence"
      "strength f = tensor id f at These"
      (strengthCoherence @These)
      [This 'a', That 0, That (1 :: Int), These 'b' 2, These 'c' (-1)]
  ]

-- * Naturality and coherence laws for braid and assoc

pairBraidNaturality :: (Int, Bool) -> Bool
pairBraidNaturality x =
  (braid . tensor ((+ 1) :: Int -> Int) not) x
    == (tensor not ((+ 1) :: Int -> Int) . braid) x

eitherBraidNaturality :: Either Int Bool -> Bool
eitherBraidNaturality x =
  (braid . tensor ((+ 1) :: Int -> Int) not) x
    == (tensor not ((+ 1) :: Int -> Int) . braid) x

theseBraidNaturality :: These Int Bool -> Bool
theseBraidNaturality x =
  (braid . tensor ((+ 1) :: Int -> Int) not) x
    == (tensor not ((+ 1) :: Int -> Int) . braid) x

pairAssocNaturality :: ((Int, Bool), Char) -> Bool
pairAssocNaturality x =
  (assoc . tensor (tensor ((+ 1) :: Int -> Int) not) (succ :: Char -> Char)) x
    == (tensor ((+ 1) :: Int -> Int) (tensor not (succ :: Char -> Char)) . assoc) x

eitherAssocNaturality :: Either (Either Int Bool) Char -> Bool
eitherAssocNaturality x =
  (assoc . tensor (tensor ((+ 1) :: Int -> Int) not) (succ :: Char -> Char)) x
    == (tensor ((+ 1) :: Int -> Int) (tensor not (succ :: Char -> Char)) . assoc) x

braidHexagon :: ((Int, Bool), Char) -> Bool
braidHexagon x =
  (assoc . braid . assoc) x
    == (tensor id braid . assoc . tensor braid id) x

braidHexagon' :: (Int, (Bool, Char)) -> Bool
braidHexagon' x =
  (assoc' . braid . assoc') x
    == (tensor braid id . assoc' . tensor id braid) x

assocPentagon :: (((Int, Bool), Char), Double) -> Bool
assocPentagon x =
  (assoc . assoc) x
    == (tensor id assoc . assoc . tensor assoc id) x

structuralNaturalityAxioms :: [Axiom]
structuralNaturalityAxioms =
  [ axiom "braid naturality" "tensor f g .> braid = braid .> tensor g f at (,)" pairBraidNaturality [(0, False), (3, True)],
    axiom "braid naturality" "tensor f g .> braid = braid .> tensor g f at Either" eitherBraidNaturality [Left 0, Left 3, Right False, Right True],
    axiom "braid naturality" "tensor f g .> braid = braid .> tensor g f at These" theseBraidNaturality [This 0, That False, That True, These 3 False],
    axiom "assoc naturality" "tensor (tensor f g) h .> assoc = assoc .> tensor f (tensor g h) at (,)" pairAssocNaturality [((0, False), 'a'), ((3, True), 'z')],
    axiom "assoc naturality" "tensor (tensor f g) h .> assoc = assoc .> tensor f (tensor g h) at Either" eitherAssocNaturality [Left (Left 0), Left (Right False), Right 'z'],
    axiom "braid hexagon" "assoc .> braid .> assoc = tensor braid id .> assoc .> tensor id braid at (,)" braidHexagon [((0, False), 'a'), ((3, True), 'z')],
    axiom "braid hexagon'" "assoc' .> braid .> assoc' = tensor id braid .> assoc' .> tensor braid id at (,)" braidHexagon' [(0, (False, 'a')), (3, (True, 'z'))],
    axiom "assoc pentagon" "assoc .> assoc = tensor assoc id .> assoc .> tensor id assoc at (,)" assocPentagon [(((0, False), 'a'), 1.5), (((3, True), 'z'), 2.5)]
  ]

-- * Trace laws and the K/Op instances

-- | The traced-category structural laws at the base instances: vanishing
-- (tracing over the unit), yanking (tracing a braid), tightening (payload
-- morphisms pass through), sliding (a morphism slides across the channel),
-- and the These scheduled interleaving. These used to live only as long
-- doctest derivations; they are checks here.
traceStructuralLawsOk :: Bool
traceStructuralLawsOk =
  trace (unitl' . ((+ 1) :: Int -> Int) . unitl :: ((), Int) -> ((), Int)) 5 == 6
    && trace ((\(a, b) -> (b, a)) :: (Int, Int) -> (Int, Int)) 42 == 42
    && trace (incFst . dblSnd) 5 == 11
    && trace ((\(a, b) -> (b + 1, a)) :: (Int, Int) -> (Int, Int)) 5 == 6
    && trace (unitl' . ((+ 1) :: Int -> Int) . unitl :: Either Void Int -> Either Void Int) 5 == 6
    && trace swapEitherInt 42 == 42
    && trace (fmap ((+ 1) :: Int -> Int) . fmap (* 2) :: Either Void Int -> Either Void Int) 5 == 11
    && trace (unitl' . ((+ 1) :: Int -> Int) . unitl :: These Void Int -> These Void Int) 5 == 6
    && trace theseStep 3 == 2
    && trace theseExit 7 == 70
  where
    swapEitherInt :: Either Int Int -> Either Int Int
    swapEitherInt (Left a) = Right a
    swapEitherInt (Right a) = Left a
    incFst, dblSnd :: (Int, Int) -> (Int, Int)
    incFst (x, a) = (x, a + 1)
    dblSnd (x, a) = (x, a * 2)
    theseExit :: These Int Int -> These Int Int
    theseExit (That x) = This x
    theseExit (This s) = These (s + 1) (s * 10)
    theseExit (These s c) = These (s + 1) (s * 10)
    theseStep :: These Int Int -> These Int Int
    theseStep = \case
      That x
        | x > 0 -> This (x - 1)
        | otherwise -> That x
      This 0 -> That 0
      This s -> These (s - 1) s

-- | Trace Either for a generic monad (the OVERLAPPABLE @K m@ instance) and for
-- the OVERLAPPING @K IO@ delimited-continuation instance; both agree with the
-- iteration semantics and the IO path counts each step once.
traceEitherKOk :: Bool
traceEitherKOk =
  runIdentity (runK (trace (countTo 3)) ()) == 3
    && runIdentity (runK (trace (countTo 0)) ()) == 0
  where
    countTo :: Int -> K Identity (Either Int ()) (Either Int Int)
    countTo target = K $ \case
      Left n
        | n < target -> pure (Left (n + 1))
        | otherwise -> pure (Right n)
      Right () -> pure (Left 0)

-- | Trace These for a generic monad mirrors the pure iterative loop:
-- 'This' feeds back, 'That' and @These@ exit with the payload.
traceTheseKOk :: Bool
traceTheseKOk =
  runIdentity (runK (trace step) 3) == 2
    && runIdentity (runK (trace step) 0) == 0
    && runIdentity (runK (trace exitAt7) 7) == 70
  where
    step :: K Identity (These Int Int) (These Int Int)
    step = K $ \case
      That x
        | x > 0 -> pure (This (x - 1))
        | otherwise -> pure (That x)
      This s -> pure (These (s - 1) s)
      These s c -> pure (These (s - 1) c)
    exitAt7 :: K Identity (These Int Int) (These Int Int)
    exitAt7 = K $ \case
      That x -> pure (This x)
      This s -> pure (These (s + 1) (s * 10))
      These s _ -> pure (These (s + 1) (s * 10))

traceEitherIOOk :: IO Bool
traceEitherIOOk = do
  ref <- newIORef (0 :: Int)
  let body :: K IO (Either Int ()) (Either Int Int)
      body = K $ \case
        Left n
          | n < (3 :: Int) -> modifyIORef' ref (+ 1) >> pure (Left (n + 1))
          | otherwise -> pure (Right n)
        Right () -> pure (Left 0)
  result <- runK (trace body) ()
  steps <- readIORef ref
  pure (result == 3 && steps == 3)

-- | Co-trace at Op agrees with the trace of the flipped body on cartesian
-- and Either bodies.
traceOpOk :: Bool
traceOpOk =
  runOp (trace (Op acc)) (5 :: Int) == 10
    && trace acc (5 :: Int) == 10
    && runOp (trace (Op halveOrBump)) (5 :: Int) == 3
  where
    acc :: (Int, Int) -> (Int, Int)
    acc (s, a) = (s + a, a * 2)
    halveOrBump :: Either Int Int -> Either Int Int
    halveOrBump = \case
      Right n -> Left (n + 1)
      Left n
        | even n -> Right (n `div` 2)
        | otherwise -> Left (n + 1)

-- | K Identity and Op associator round trips, closing the inverse-law gap for
-- the lifted structural instances.
assocKOpOk :: Bool
assocKOpOk =
  runIdentity (runK (assoc . assoc' :: K Identity (Int, (Int, Int)) (Int, (Int, Int))) (1, (2, 3))) == (1, (2, 3))
    && runIdentity (runK (assoc' . assoc :: K Identity ((Int, Int), Int) ((Int, Int), Int)) ((1, 2), 3)) == ((1, 2), 3)
    && runOp (assoc :: Op (->) ((Int, Int), Int) (Int, (Int, Int))) (1, (2, 3)) == ((1, 2), 3)
    && runOp (assoc' :: Op (->) (Int, (Int, Int)) ((Int, Int), Int)) ((1, 2), 3) == (1, (2, 3))

traceInstanceAxioms :: [Axiom]
traceInstanceAxioms =
  [ assert "trace structural laws: vanishing, yanking, tightening, sliding at (,)/Either/These" traceStructuralLawsOk,
    assert "Trace Either (K m) at Identity iterates to the target" traceEitherKOk,
    assert "Trace These (K m) at Identity matches the pure iterative loop" traceTheseKOk,
    assertIO "Trace Either (K IO) iterates with delimited continuations and counts steps" traceEitherIOOk,
    assert "Op co-trace agrees with the trace of the flipped body at (,) and Either" traceOpOk,
    assert "K Identity and Op associator round trips" assocKOpOk
  ]

-- * Uniformity / sliding oracles for Either feedback

--
-- Equations observed at the supplied open and closed bodies:
--

-- * uniformity hypothesis:

--   @uniformitySrcOpen .> fmap h = fmap h .> uniformityTgtOpen@.

-- * uniformity conclusion: @trace uniformitySrcClosed = trace uniformityTgtClosed@.

-- * sliding: @trace slidingLhsClosed = trace slidingRhsClosed@.

--
-- The hypothesis is checked separately so a failed precondition cannot be
-- mistaken for a failed uniformity conclusion.
--
-- The closed loops below re-embed the feedback wire as the carrier via
-- @assoc .> f .> assoc'@, keeping the vacuous 'Void' carrier explicit, and
-- close the loop with 'trace'.

-- | Open loop body for the uniformity witness: a fresh input @a@ moves
-- onto the feedback wire; a fed-back @n@ halts with 7 or 9 by the wire
-- value's parity.
uniformitySrcOpen :: Either Void (Either Int Int) -> Either Void (Either Int Int)
uniformitySrcOpen (Right (Right a)) = Right (Left a)
uniformitySrcOpen (Right (Left n)) = Right (Right (if odd n then 7 else 9))
uniformitySrcOpen (Left v) = absurd v

-- | Target body: same loop with the feedback wire quotiented by
-- @odd :: Int -> Bool@.
uniformityTgtOpen :: Either Void (Either Bool Int) -> Either Void (Either Bool Int)
uniformityTgtOpen (Right (Right a)) = Right (Left (odd a))
uniformityTgtOpen (Right (Left b)) = Right (Right (if b then 7 else 9))
uniformityTgtOpen (Left v) = absurd v

-- | Uniformity hypothesis on the open bodies: quotienting the feedback
-- wire with @odd@ commutes with the two bodies.  Checked separately from
-- the conclusion so a hypothesis failure is not read as a law failure.
uniformityHypothesisOk :: Bool
uniformityHypothesisOk =
  let h :: Either Int Int -> Either Bool Int
      h = first odd
      payloadSpace :: [Either Void (Either Int Int)]
      payloadSpace = map Right [Right 0, Right 1, Right 2, Left 0, Left 1, Left 2]
   in all (\x -> fmap h (uniformitySrcOpen x) == uniformityTgtOpen (fmap h x)) payloadSpace

-- | Closed uniformity loops: the feedback wire becomes the carrier via
-- the associator plumbing.
uniformitySrcClosed :: Either (Either Void Int) Int -> Either (Either Void Int) Int
uniformitySrcClosed = assoc .> uniformitySrcOpen .> assoc'

uniformityTgtClosed :: Either (Either Void Bool) Int -> Either (Either Void Bool) Int
uniformityTgtClosed = assoc .> uniformityTgtOpen .> assoc'

-- | Uniformity conclusion: a non-injective two-cell makes feedback
-- invariant under a genuine quotient of the feedback wire.  Both wires
-- carry two reachable values and the halt value depends on which wire
-- state the loop halts from, so this distinguishes "invariant under
-- quotient" from "collapse to a point" — a trace that ignored the wire
-- entirely would still agree.
uniformityOk :: Bool
uniformityOk =
  let traceOk = all (\n -> trace uniformitySrcClosed n == trace uniformityTgtClosed n) [0 .. 3]
   in uniformityHypothesisOk && traceOk

-- | A three-element cyclic group for the sliding witness.  We need an
-- isomorphism that is not self-inverse; 'Bool' has only identity,
-- negation, and constants, so it cannot carry a non-involutive iso.
data Z3 = Z0 | Z1 | Z2
  deriving (Eq, Show)

-- | Cyclic shift on 'Z3'.
nextZ3 :: Z3 -> Z3
nextZ3 Z0 = Z1
nextZ3 Z1 = Z2
nextZ3 Z2 = Z0

-- | Loop body for the sliding witness: steps through 'Z3' and halts with
-- a value depending on the wire state, so the wire is genuinely observed.
slidingF :: Either Void (Either Z3 Int) -> Either Void (Either Z3 Int)
slidingF (Right (Right a))
  | even a = Right (Left Z0)
slidingF (Right (Right _)) = Right (Left Z1)
slidingF (Right (Left Z0)) = Right (Right 10)
slidingF (Right (Left Z1)) = Right (Right 20)
slidingF (Right (Left Z2)) = Right (Right 30)
slidingF (Left v) = absurd v

-- | The sliding isomorphism: @nextZ3@ on the feedback wire, identity on
-- the payload.
slidingH :: Either Void (Either Z3 Int) -> Either Void (Either Z3 Int)
slidingH (Right (Left z)) = Right (Left (nextZ3 z))
slidingH (Right (Right a)) = Right (Right a)
slidingH (Left v) = absurd v

-- | Closed sliding loops: @h@ before @f@ versus @f@ before @h@.
slidingLhsClosed, slidingRhsClosed :: Either (Either Void Z3) Int -> Either (Either Void Z3) Int
slidingLhsClosed = assoc .> (slidingH . slidingF) .> assoc'
slidingRhsClosed = assoc .> (slidingF . slidingH) .> assoc'

-- | Sliding (dinaturality) for an isomorphism on the feedback wire.
-- @nextZ3@ is a three-cycle, not an involution, so applying the wire map
-- on the wrong side of the trace is observable: an outerSwap applied to the
-- wrong side strands the wire state off the 3-cycle and the two traces
-- disagree.
slidingOk :: Bool
slidingOk =
  all (\n -> trace slidingLhsClosed n == trace slidingRhsClosed n) [0 .. 3]

uniformityAxioms :: [Axiom]
uniformityAxioms =
  [assert "Either uniformity: feedback respects non-injective two-cell" uniformityOk]

slidingAxioms :: [Axiom]
slidingAxioms =
  [assert "Either sliding (dinaturality) for isomorphism" slidingOk]

-- * Runner agreement

--
-- Equations observed at the supplied machines and inputs:
--

-- * tail loop: @trace (either down down) = run knot = eval netLoop@ pointwise.

-- * scans: @scanM seed machine inputs = direct seed machine inputs@.

-- * finite folds: @foldM seed machine inputs = last (scanM seed machine inputs)@.

--
-- These are execution agreements, not traced-category class laws.

-- | One terminating tail loop through 'Trace', 'Knot', and Net's traced
-- codiagonal. Zero covers immediate exit; five requires feedback. An early
-- exit or an under-iterating step in any one spelling breaks agreement with
-- the other two and with the expected answer.
--
-- The Net leg runs the @SigMerge@ join and the 'Circuit.Trace.SigTrace' node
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

-- | Tape runners agree on initial and post-commit Moore output, finite prefix
-- demand, and finite scan/fold elimination. The direct reference independently
-- writes the seeded scanl discipline.
tapeLoopAgreementOk :: Bool
tapeLoopAgreementOk =
  let sumMachine = Channel (uncurry (+)) (\c -> (c, c)) :: Moore (,) Int (->) Int Int
      direct seed (Channel c e) inputs =
        snd (e seed) : go seed inputs
        where
          go _ [] = []
          go s (a : as) =
            let s' = c (s, a)
             in snd (e s') : go s' as
      emptyAndFinite =
        scanM 0 sumMachine [] == [0]
          && direct 0 sumMachine [] == [0]
          && scanM 0 sumMachine [1, 2, 3, 4] == [0, 1, 3, 6, 10]
          && direct 0 sumMachine [1, 2, 3, 4] == [0, 1, 3, 6, 10]
      initialAndPostCommit =
        scanM 0 sumMachine [7] == [0, 7]
          && scanM 0 sumMachine [1, 2, 3] == [0, 1, 3, 6]
      demand =
        take 1 (scanM 0 sumMachine (error "tape over-demand")) == [0]
          && take 1 (direct 0 sumMachine (error "tape over-demand")) == [0]
          && take 4 (scanM 0 sumMachine (1 : 2 : 3 : error "tape over-demand")) == [0, 1, 3, 6]
          && take 4 (direct 0 sumMachine (1 : 2 : 3 : error "tape over-demand")) == [0, 1, 3, 6]
      finiteFolds =
        foldM 0 sumMachine [] == 0
          && foldM 0 sumMachine [1, 2, 3, 4] == 10
          && all
            (\as -> foldM 0 sumMachine as == last (scanM 0 sumMachine as))
            [[], [7], [1, 2, 3, 4]]
   in emptyAndFinite && initialAndPostCommit && demand && finiteFolds

runnerAxioms :: [Axiom]
runnerAxioms =
  [ assert "Trace, Knot, and Net traced codiagonal agree on one tail loop" tailLoopAgreementOk,
    assert "Tape scans and finite folds agree on initial and post-commit output" tapeLoopAgreementOk
  ]

tracedTopic :: IO [Bool]
tracedTopic = do
  putStrLn "Traced oracles: base structural laws and their composite spends"
  mapM runAxiomRow $
    outerSwapAxioms
      <> braidAxioms
      <> innerSwapAxioms
      <> assocAxioms
      <> compositeAxioms
      <> strengthAxioms
      <> structuralNaturalityAxioms
      <> traceInstanceAxioms
      <> uniformityAxioms
      <> slidingAxioms
      <> runnerAxioms
