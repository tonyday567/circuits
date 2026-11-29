{-# LANGUAGE DataKinds #-}

module Axioma.Poly
  ( polyTopic,
  )
where

import Axioma.Common (Verbosity (..), checkAxiom)
import Circuit.Axioma.Test (Axiom (..))
import Circuit.Category (id, (.))
import Circuit.Poly
import Control.Monad (when)
import Prelude hiding (id, (.))

f, g, h :: Lens Int Int Int Int
f = lens (* 2) (\s b -> s + b)
g = lens (+ 3) (\s b -> s * b)
h = lens (\s -> s - 1) (\s b -> s - b)

sameLens :: Lens Int Int Int Int -> Lens Int Int Int Int -> Int -> Bool
sameLens m n s =
  let (a, putM) = applyLens m s
      (b, putN) = applyLens n s
   in a == b && all (\d -> putM d == putN d) [-2, 0, 3]

morphismRightIdentity :: Int -> Bool
morphismRightIdentity = sameLens (f . id) f

morphismLeftIdentity :: Int -> Bool
morphismLeftIdentity = sameLens (id . f) f

morphismAssociativity :: Int -> Bool
morphismAssociativity = sameLens ((h . g) . f) (h . (g . f))

monoValue :: Eval (Mono Int String) Int
monoValue = EP (EK "five", EE (\d -> 5 * d + 1))

monoObservation :: Eval (Mono Int String) Int -> (String, [Int])
monoObservation (EP (EK o, EE k)) = (o, [k d | d <- [-2, 0, 3]])

compUnitorLRoundTrip :: () -> Bool
compUnitorLRoundTrip () =
  monoObservation (runMorphism CompUnitL (runMorphism CompUnitL' monoValue))
    == monoObservation monoValue

compUnitorRRoundTrip :: () -> Bool
compUnitorRRoundTrip () =
  monoObservation (runMorphism CompUnitR (runMorphism CompUnitR' monoValue))
    == monoObservation monoValue

leftCompValue :: Eval ('Comp 'Y (Mono Int String)) Int
leftCompValue = EC ((), const ("five", ())) (\((), d) -> 5 * monoDir d + 1)

leftCompObservation :: Eval ('Comp 'Y (Mono Int String)) Int -> (String, [Int])
leftCompObservation (EC ((), hang) k) =
  (fst (hang ()), [k ((), monoIn d) | d <- [-2, 0, 3]])

compUnitorLInverse :: () -> Bool
compUnitorLInverse () =
  leftCompObservation (runMorphism CompUnitL' (runMorphism CompUnitL leftCompValue))
    == leftCompObservation leftCompValue

rightCompValue :: Eval ('Comp (Mono Int String) 'Y) Int
rightCompValue = EC (("five", ()), const ()) (\(d, ()) -> 5 * monoDir d + 1)

rightCompObservation :: Eval ('Comp (Mono Int String) 'Y) Int -> (String, [Int])
rightCompObservation (EC (i, _) k) =
  (fst i, [k (monoIn d, ()) | d <- [-2, 0, 3]])

compUnitorRInverse :: () -> Bool
compUnitorRInverse () =
  rightCompObservation (runMorphism CompUnitR' (runMorphism CompUnitR rightCompValue))
    == rightCompObservation rightCompValue

nestedValue :: Eval ('Exp Int) (Eval ('Exp Bool) Int)
nestedValue = EE (\n -> EE (\b -> n + if b then 10 else 0))

nestedRoundTrip :: (Int, Bool) -> Bool
nestedRoundTrip (n, b) =
  case compToNested (nestedToComp nestedValue) of
    EE outer -> case (outer n, nestedValue) of
      (EE actual, EE expected) -> case expected n of
        EE reference -> actual b == reference b

compValue :: Eval ('Comp ('Exp Int) ('Exp Bool)) Int
compValue = EC ((), const ()) (\(n, b) -> 2 * n + if b then 10 else 0)

compRoundTrip :: (Int, Bool) -> Bool
compRoundTrip (n, b) =
  case nestedToComp (compToNested compValue) of
    EC _ k -> k (n, b) == 2 * n + if b then 10 else 0

assocLeftValue :: Eval ('Comp ('Comp ('Exp Int) ('Exp Bool)) ('Exp Char)) String
assocLeftValue =
  EC
    (((), const ()), const ())
    (\((n, b), c) -> show n <> ":" <> show b <> ":" <> [c])

assocLeftRoundTrip :: ((Int, Bool), Char) -> Bool
assocLeftRoundTrip path@((n, b), c) =
  case runMorphism CompAssocR (runMorphism CompAssocL assocLeftValue) of
    EC _ k -> k path == show n <> ":" <> show b <> ":" <> [c]

assocRightValue :: Eval ('Comp ('Exp Int) ('Comp ('Exp Bool) ('Exp Char))) String
assocRightValue =
  EC
    ((), \_ -> ((), const ()))
    (\(n, (b, c)) -> show (n + 1) <> ":" <> show b <> ":" <> [c])

assocRightRoundTrip :: (Int, (Bool, Char)) -> Bool
assocRightRoundTrip path@(n, (b, c)) =
  case runMorphism CompAssocL (runMorphism CompAssocR assocRightValue) of
    EC _ k -> k path == show (n + 1) <> ":" <> show b <> ":" <> [c]

cellStep :: (Int, Int) -> Int
cellStep (s, i) = 2 * s + i

cellOutput :: Int -> String
cellOutput s = "state:" <> show s

cellRoundTrip :: Int -> Bool
cellRoundTrip s =
  let (step, output) = evalAsCell (cellAsEval cellStep cellOutput)
   in output s == cellOutput s && all (\i -> step (s, i) == cellStep (s, i)) [-2, 0, 3]

evalCell :: Int -> Eval (Mono Int String) Int
evalCell s = EP (EK ("cell:" <> show s), EE (\i -> s * s - i))

evalCellRoundTrip :: Int -> Bool
evalCellRoundTrip s =
  let (step, output) = evalAsCell evalCell
   in monoObservation (cellAsEval step output s) == monoObservation (evalCell s)

eitherPrism :: Morphism (Mono (Either Int String) (Either Int String)) ('Sum (Mono Int Int) (Mono (Either Int String) (Either Int String)))
eitherPrism = prism match Left
  where
    match (Left n) = Left n
    match (Right s) = Right (Right s)

prismUnmatched :: Either Int String -> Bool
prismUnmatched source =
  case runMorphism eitherPrism (EP (EK source, EE id)) of
    ES (Right (EP (EK s', EE k))) ->
      s' == source
        && k (Left 9) == Left 9
        && k (Right "next") == Right "next"
        && prismMatch eitherPrism source == Right source
    ES (Left (EP (EK n, EE k))) ->
      source == Left n
        && k 4 == Left 4
        && prismMatch eitherPrism source == Left n

categoryAxioms :: [Axiom]
categoryAxioms =
  [ Axiom "Morphism right identity" "runMorphism (f . id) == runMorphism f through get and put" morphismRightIdentity [-2, 0, 3],
    Axiom "Morphism left identity" "runMorphism (id . f) == runMorphism f through get and put" morphismLeftIdentity [-2, 0, 3],
    Axiom "Morphism associativity" "point-dependent lens composition associates" morphismAssociativity [-2, 0, 3]
  ]

compositionAxioms :: [Axiom]
compositionAxioms =
  [ Axiom "left unitor" "CompUnitL . CompUnitL' == id with nonidentity pins" compUnitorLRoundTrip [()],
    Axiom "left unitor inverse" "CompUnitL' . CompUnitL == id with a nonconstant pin assignment" compUnitorLInverse [()],
    Axiom "right unitor" "CompUnitR . CompUnitR' == id with nonidentity pins" compUnitorRRoundTrip [()],
    Axiom "right unitor inverse" "CompUnitR' . CompUnitR == id with a nonconstant pin assignment" compUnitorRInverse [()],
    Axiom "nested/comp round trip" "compToNested . nestedToComp preserves every observed direction" nestedRoundTrip [(n, b) | n <- [-2, 0, 3], b <- [False, True]],
    Axiom "comp/nested round trip" "nestedToComp . compToNested preserves every observed path" compRoundTrip [(n, b) | n <- [-2, 0, 3], b <- [False, True]],
    Axiom "associator left/right" "CompAssocR . CompAssocL preserves nested direction paths" assocLeftRoundTrip [((n, b), c) | n <- [-2, 3], b <- [False, True], c <- "xz"],
    Axiom "associator right/left" "CompAssocL . CompAssocR preserves nested direction paths" assocRightRoundTrip [(n, (b, c)) | n <- [-2, 3], b <- [False, True], c <- "xz"]
  ]

interfaceAxioms :: [Axiom]
interfaceAxioms =
  [ Axiom "cell/eval round trip" "evalAsCell . cellAsEval preserves output and transition" cellRoundTrip [-2, 0, 3],
    Axiom "eval/cell round trip" "cellAsEval . evalAsCell preserves positions and pin maps" evalCellRoundTrip [-2, 0, 3],
    Axiom "prism branches" "matched build and unmatched identity backward maps are both preserved" prismUnmatched [Left (-2), Left 7, Right "", Right "keep"]
  ]

polyTopic :: Verbosity -> IO [Bool]
polyTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Poly oracles: Morphism category, composition product, cells, and prisms"
  mapM (checkAxiom verbosity) $ categoryAxioms <> compositionAxioms <> interfaceAxioms
