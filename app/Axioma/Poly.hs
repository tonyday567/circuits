{-# LANGUAGE DataKinds #-}

module Axioma.Poly
  ( polyTopic,
  )
where

import Circuit.Axioma.Test (Axiom (..), Verbosity (..), checkAxiom)
import Circuit.Channel (Channel (..))
import Circuit.Poly
import Control.Monad (when)
import Prelude

f, g, h :: Lens Int Int Int Int
f = lens (* 2) (\s b -> s + b)
g = lens (+ 3) (\s b -> s * b)
h = lens (\s -> s - 1) (\s b -> s - b)

sameLens :: Lens Int Int Int Int -> Lens Int Int Int Int -> Int -> Bool
sameLens m n s =
  let (a, putM) = applyLens m s
      (b, putN) = applyLens n s
   in a == b && all (\d -> putM d == putN d) [-2, 0, 3]

idLens :: Lens Int Int Int Int
idLens = lens id (\_ b -> b)

lensRightIdentity :: Int -> Bool
lensRightIdentity = sameLens (composeLens f idLens) f

lensLeftIdentity :: Int -> Bool
lensLeftIdentity = sameLens (composeLens idLens f) f

lensAssociativity :: Int -> Bool
lensAssociativity = sameLens (composeLens (composeLens h g) f) (composeLens h (composeLens g f))

-- | A lawful monomial lens: get the first component, replace it.
firstLens :: Lens (Int, Int) (Int, Int) Int Int
firstLens = lens fst (\(_, b) a -> (a, b))

lensGetPut :: (Int, Int) -> Bool
lensGetPut s =
  let (a, put) = applyLens firstLens s
   in put a == s

lensPutGet :: (Int, Int, Int) -> Bool
lensPutGet (s0, s1, b) =
  let s = (s0, s1)
      (_, put) = applyLens firstLens s
   in fst (applyLens firstLens (put b)) == b

lensPutPut :: (Int, Int, Int, Int) -> Bool
lensPutPut (s0, s1, b1, b2) =
  let s = (s0, s1)
      (_, put) = applyLens firstLens s
   in put b2 == snd (applyLens firstLens (put b1)) b2

-- | Viewing after a put observes the replacement (identity lens).
lensViewAfterPut :: (Int, Int) -> Bool
lensViewAfterPut (s, b) =
  let (_, put) = applyLens idLens s
      (a, _) = applyLens idLens (put b)
   in a == b

-- | The last replacement wins (identity lens).
lensLastReplacementWins :: (Int, Int, Int) -> Bool
lensLastReplacementWins (s, b, b') =
  let (_, put) = applyLens idLens s
      (_, put') = applyLens idLens (put b)
   in put' b' == put b'

uniformLensLaw :: Int -> Bool
uniformLensLaw s =
  let l = uniformLens (+ 1) (subtract 1) :: Lens Int Int Int Int
      (a, put) = applyLens l s
   in a == s + 1 && all (\b -> put b == b - 1) [-2, 0, 5]

-- | A Moore machine with non-identity commit and output maps.
mooreSystem :: MooreP (,) Int (->) (Mono Int String)
mooreSystem = Channel (\(n, d) -> n * 2 + d) (\n -> ((), "n=" <> show n))

mooreEvalRoundTrip :: Int -> Bool
mooreEvalRoundTrip ch =
  let Channel c e = evalAsMooreP (moorePAsEval mooreSystem)
      Channel c0 e0 = mooreSystem
   in all (\d -> c (ch, d) == c0 (ch, d)) [-2, 0, 3] && e ch == e0 ch

evalOf :: Int -> Eval (Mono Int String) Int
evalOf s = EM ("cell:" <> show s) (\d -> s * s - d)

moorePAsEvalRoundTrip :: Int -> Bool
moorePAsEvalRoundTrip s =
  case (moorePAsEval (evalAsMooreP evalOf) s, evalOf s) of
    (EM o k, EM o0 k0) -> o == o0 && all (\d -> k d == k0 d) [-2, 0, 3]

cellStep :: (Int, Int) -> Int
cellStep (s, i) = 2 * s + i

cellOutput :: Int -> String
cellOutput s = "state:" <> show s

cellRoundTrip :: Int -> Bool
cellRoundTrip s =
  let (step, output) = evalAsCell (cellAsEval cellStep cellOutput)
   in output s == cellOutput s && all (\i -> step (s, i) == cellStep (s, i)) [-2, 0, 3]

evalCell :: Int -> Eval (Mono Int String) Int
evalCell s = EM ("cell:" <> show s) (\i -> s * s - i)

evalCellRoundTrip :: Int -> Bool
evalCellRoundTrip s =
  let (step, output) = evalAsCell evalCell
   in case (cellAsEval step output s, evalCell s) of
        (EM o k, EM o0 k0) -> o == o0 && all (\d -> k d == k0 d) [-2, 0, 3]

-- | Type-level witness that the Dirichlet directions and positions are the
-- coordinatewise products of the two Mono factors.
tensorDirWitness :: (Int, Char) -> Dir (PTensor (Mono Int Bool) (Mono Char String))
tensorDirWitness = id

tensorPosWitness :: (Bool, String) -> Pos (PTensor (Mono Int Bool) (Mono Char String))
tensorPosWitness = id

-- | Explicit Pos/Dir equations: the tensor directions and positions are
-- definitionally the Mono pair's coordinates.
parallelProductReading :: ((Int, Bool), (String, Int)) -> Bool
parallelProductReading (ds, ps) =
  let tensorDirs :: Dir (PTensor (Mono Int String) (Mono Bool Int))
      tensorDirs = ds
      tensorPositions :: Pos (PTensor (Mono Int String) (Mono Bool Int))
      tensorPositions = ps
      monoDirs :: Dir (Mono (Int, Bool) (String, Int))
      monoDirs = tensorDirs
      monoPositions :: Pos (Mono (Int, Bool) (String, Int))
      monoPositions = tensorPositions
   in monoDirs == ds && monoPositions == ps

tensorValue :: Eval (PTensor (Mono Int Bool) (Mono Char String)) String
tensorValue = EM (True, "pos") (\(d, c) -> show d ++ [c])

tensorMonoRoundTrip :: () -> Bool
tensorMonoRoundTrip () =
  case tensorMono tensorValue of
    EM p k -> tensorPosWitness p == (True, "pos") && k (tensorDirWitness (7, 'x')) == "7x"

tensorParallel :: MooreP (,) (Int, Int) (->) (PTensor (Mono Int Int) (Mono Int Int))
tensorParallel = Channel (\((s1, s2), (d1, d2)) -> (s1 + d1, s2 + d2)) (\(s1, s2) -> ((), (s1, s2)))

tensorMooreRoundTrip :: (Int, Int) -> Bool
tensorMooreRoundTrip s =
  case moorePAsEval tensorParallel s of
    EM o k -> o == s && k (2, 3) == (fst s + 2, snd s + 3)

-- | An uncurried pairing @X ⊗ O y^I ⇒ Y@ for monomial @X = Mono da a@ is a
-- function @(a, o) -> (da, i)@, i.e. the pair lens
-- @'Lens' (a, o) (da, i) () ()@ (its @put@ at @()@). 'toMealy' and
-- 'fromMealy' are inverse uncurrying: Poly needs no Hom, curry, apply, or
-- Morphism term for it.
pairLens :: Lens (Int, Int) (Int, Int) () ()
pairLens = lens (const ()) (\(a, o) () -> (a + o, o * 2))

toMealy :: Lens (a, o) (da, i) () () -> (a, o) -> (da, i)
toMealy l s = snd (applyLens l s) ()

fromMealy :: ((a, o) -> (da, i)) -> Lens (a, o) (da, i) () ()
fromMealy k = lens (const ()) (\s () -> k s)

pairingRoundTrip :: (Int, Int) -> Bool
pairingRoundTrip s = toMealy (fromMealy (toMealy pairLens)) s == toMealy pairLens s

lensAxioms :: [Axiom]
lensAxioms =
  [ Axiom "lens right identity" "composeLens f id == f through get and put" lensRightIdentity [-2, 0, 3],
    Axiom "lens left identity" "composeLens id f == f through get and put" lensLeftIdentity [-2, 0, 3],
    Axiom "lens associativity" "point-dependent lens composition associates" lensAssociativity [-2, 0, 3],
    Axiom "lens get-put" "put s (get s) == s for the first-component lens" lensGetPut [(a, b) | a <- [-1, 0, 4], b <- [2, 5]],
    Axiom "lens put-get" "get (put s b) == b for the first-component lens" lensPutGet [(a, b, c) | a <- [-1, 0], b <- [2, 5], c <- [-3, 7]],
    Axiom "lens put-put" "put (put s b1) b2 == put s b2 for the first-component lens" lensPutPut [(a, b, c, d) | a <- [-1, 0], b <- [2], c <- [-3, 7], d <- [1, 9]],
    Axiom "lens view-after-put" "viewing after put observes the replacement" lensViewAfterPut [(s, b) | s <- [-2, 0, 3], b <- [-1, 2]],
    Axiom "lens last-replacement-wins" "the last replacement wins" lensLastReplacementWins [(s, b, b') | s <- [-2, 0], b <- [-1, 2], b' <- [1, 4]],
    Axiom "uniform lens" "uniformLens backward map ignores the source position" uniformLensLaw [-2, 0, 5]
  ]

interfaceAxioms :: [Axiom]
interfaceAxioms =
  [ Axiom "moore/eval round trip" "evalAsMooreP . moorePAsEval preserves commit and emit" mooreEvalRoundTrip [-2, 0, 3],
    Axiom "eval/moore round trip" "moorePAsEval . evalAsMooreP preserves positions and pin maps" moorePAsEvalRoundTrip [-2, 0, 3],
    Axiom "cell/eval round trip" "evalAsCell . cellAsEval preserves output and transition" cellRoundTrip [-2, 0, 3],
    Axiom "eval/cell round trip" "cellAsEval . evalAsCell preserves positions and pin maps" evalCellRoundTrip [-2, 0, 3],
    Axiom "tensor mono round trip" "PTensor (Mono i o) (Mono j p) is Mono (i,j) (o,p) at values" tensorMonoRoundTrip [()],
    Axiom "PTensor Pos/Dir equality" "PTensor positions and directions are exactly the Mono pair" parallelProductReading [((i, b), (o, n)) | i <- [-2, 3], b <- [False, True], o <- ["x"], n <- [0, 7]],
    Axiom "tensor parallel Moore" "two heads fire together with paired directions and positions" tensorMooreRoundTrip [(1, 10), (0, -3)],
    Axiom "monomial universal pairing" "a monomial pairing is a pair lens; toMealy/fromMealy are inverse uncurrying" pairingRoundTrip [(1, 2), (0, 0), (-3, 5)]
  ]

polyTopic :: Verbosity -> IO [Bool]
polyTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Poly oracles: monomial interfaces, Dirichlet tensor, Moore round trips, and pair lenses"
  mapM (checkAxiom verbosity) $ lensAxioms <> interfaceAxioms
