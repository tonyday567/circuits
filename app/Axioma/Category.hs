module Axioma.Category
  ( categoryTopic,
  )
where

import Axioma.Run (runAxiomRow)
import Circuit.Axioma.Test (Axiom, axiom)
import Circuit.Category
import Data.Functor.Identity (Identity (..))
import Prelude hiding (id, (.))

functionF :: Int -> Int
functionF = (+ 1)

functionIdentity :: Int -> Int
functionIdentity = id

functionRightIdentity :: Int -> Bool
functionRightIdentity a = (functionF . functionIdentity) a == functionF a

functionLeftIdentity :: Int -> Bool
functionLeftIdentity a = (functionIdentity . functionF) a == functionF a

functionAssociativity :: Int -> Bool
functionAssociativity a =
  (((\n -> n - 7) . (* 3)) . (+ 1)) a
    == ((\n -> n - 7) . ((* 3) . (+ 1))) a

functionAliases :: Int -> Bool
functionAliases a =
  (a |> (+ 1) |> (* 2)) == ((+ 1) .> (* 2)) a
    && ((* 2) <. (+ 1)) a == ((* 2) . (+ 1)) a

kIdentity :: K [] Int Int
kIdentity = id

kF, kG, kH :: K [] Int Int
kF = K (\a -> [a + 1, a - 1])
kG = K (\a -> [a * 2, a + 3])
kH = K (\a -> [a - 4, a * a])

kRightIdentity :: Int -> Bool
kRightIdentity a = runK (kF . kIdentity) a == runK kF a

kLeftIdentity :: Int -> Bool
kLeftIdentity a = runK (kIdentity . kF) a == runK kF a

kAssociativity :: Int -> Bool
kAssociativity a = runK ((kH . kG) . kF) a == runK (kH . (kG . kF)) a

opIdentity :: Op (->) Int Int
opIdentity = id

opF, opG, opH :: Op (->) Int Int
opF = Op (+ 1)
opG = Op (* 2)
opH = Op (\a -> a - 3)

opRightIdentity :: Int -> Bool
opRightIdentity a = runOp (opF . opIdentity) a == runOp opF a

opLeftIdentity :: Int -> Bool
opLeftIdentity a = runOp (opIdentity . opF) a == runOp opF a

opAssociativity :: Int -> Bool
opAssociativity a = runOp ((opH . opG) . opF) a == runOp (opH . (opG . opF)) a

coKIdentity :: CoK Identity Int Int
coKIdentity = id

coIdentityF, coIdentityG, coIdentityH :: CoK Identity Int Int
coIdentityF = CoK (\(Identity a) -> a + 1)
coIdentityG = CoK (\(Identity a) -> a * 2)
coIdentityH = CoK (\(Identity a) -> a - 3)

coKIdentityCategory :: Int -> Bool
coKIdentityCategory a =
  runCoK (coIdentityF . coKIdentity) (Identity a) == runCoK coIdentityF (Identity a)
    && runCoK (coKIdentity . coIdentityF) (Identity a) == runCoK coIdentityF (Identity a)
    && runCoK ((coIdentityH . coIdentityG) . coIdentityF) (Identity a)
      == runCoK (coIdentityH . (coIdentityG . coIdentityF)) (Identity a)

coPairIdentity :: CoK ((,) Int) Int Int
coPairIdentity = id

coPairF, coPairG, coPairH :: CoK ((,) Int) Int Int
coPairF = CoK (\(s, a) -> a + s)
coPairG = CoK (\(s, a) -> a * s)
coPairH = CoK (\(s, a) -> a - s)

coKPairCategory :: (Int, Int) -> Bool
coKPairCategory sa =
  runCoK (coPairF . coPairIdentity) sa == runCoK coPairF sa
    && runCoK (coPairIdentity . coPairF) sa == runCoK coPairF sa
    && runCoK ((coPairH . coPairG) . coPairF) sa
      == runCoK (coPairH . (coPairG . coPairF)) sa

identityComonadLaws :: Int -> Bool
identityComonadLaws a =
  let wa = Identity a
   in extract (duplicate wa) == wa
        && fmap extract (duplicate wa) == wa
        && duplicate (duplicate wa) == fmap duplicate (duplicate wa)
        && extend extract wa == wa

pairComonadLaws :: (Int, Int) -> Bool
pairComonadLaws sa =
  let f (s, a) = a + 2 * s
      g (s, a) = a * s - s
   in extract (duplicate sa) == sa
        && fmap extract (duplicate sa) == sa
        && duplicate (duplicate sa) == fmap duplicate (duplicate sa)
        && extend extract sa == sa
        && extract (extend f sa) == f sa
        && extend f (extend g sa) == extend (f . extend g) sa

functionLikeIdentity :: Int -> Bool
functionLikeIdentity a =
  (function id :: Int -> Int) a == functionIdentity a
    && runK (function id :: K [] Int Int) a == runK id a

functionLikeComposition :: Int -> Bool
functionLikeComposition a =
  (function ((+ 1) . (* 2)) :: Int -> Int) a == (function (+ 1) . function (* 2)) a
    && runK (function ((+ 1) . (* 2)) :: K [] Int Int) a
      == runK (function (+ 1) . function (* 2)) a

profunctorFunctionIdentity :: Int -> Bool
profunctorFunctionIdentity a =
  dimap id id functionF a == functionF a
    && lmap id functionF a == functionF a
    && rmap id functionF a == functionF a
    && lmap (+ 1) functionF a == dimap (+ 1) id functionF a
    && rmap (* 2) functionF a == dimap id (* 2) functionF a
    && dimap (+ 1) (* 2) (+ 3) a == (a + 4) * 2

profunctorFunctionComposition :: Int -> Bool
profunctorFunctionComposition a =
  dimap (f . g) (h . j) functionF a
    == dimap g h (dimap f j functionF) a
  where
    f = (+ 1) :: Int -> Int
    g = (* 2) :: Int -> Int
    h = (+ 3) :: Int -> Int
    j = (* 4) :: Int -> Int

categoryAxioms :: [Axiom]
categoryAxioms =
  [ axiom "function right identity" "f . id == f" functionRightIdentity [-2, 0, 3],
    axiom "function left identity" "id . f == f" functionLeftIdentity [-2, 0, 3],
    axiom "function associativity" "(h . g) . f == h . (g . f)" functionAssociativity [-2, 0, 3],
    axiom "operator aliases" "|>, .>, and <. agree with application and composition" functionAliases [-2, 0, 3],
    axiom "K right identity" "f . id == f over branching lists" kRightIdentity [-2, 0, 3],
    axiom "K left identity" "id . f == f over branching lists" kLeftIdentity [-2, 0, 3],
    axiom "K associativity" "K [] composition associates with branching at every stage" kAssociativity [-2, 0, 3],
    axiom "Op right identity" "f . id == f in the opposite category" opRightIdentity [-2, 0, 3],
    axiom "Op left identity" "id . f == f in the opposite category" opLeftIdentity [-2, 0, 3],
    axiom "Op associativity" "opposite composition associates" opAssociativity [-2, 0, 3],
    axiom "CoK Identity category" "CoK Identity satisfies identity and associativity" coKIdentityCategory [-2, 0, 3],
    axiom "CoK pair category" "state-reading CoK composition satisfies identity and associativity" coKPairCategory [(s, a) | s <- [1, 2, 3], a <- [0, 7]]
  ]

comonadAxioms :: [Axiom]
comonadAxioms =
  [ axiom "Identity comonad" "extract, duplicate, and extend satisfy the comonad laws" identityComonadLaws [-2, 0, 3],
    axiom "pair comonad" "all three comonad laws and all three extend consequences" pairComonadLaws [(s, a) | s <- [1, 2, 3], a <- [0, 7]]
  ]

functionLikeAxioms :: [Axiom]
functionLikeAxioms =
  [ axiom "function identity" "function id == id at functions and K []" functionLikeIdentity [-2, 0, 3],
    axiom "function composition" "function (f . g) == function f . function g" functionLikeComposition [-2, 0, 3]
  ]

profunctorAxioms :: [Axiom]
profunctorAxioms =
  [ axiom "function profunctor identity and one-sided defaults" "dimap id id == id; lmap/rmap agree with dimap; a concrete map has the expected value" profunctorFunctionIdentity [-2, 0, 3],
    axiom "function profunctor composition" "dimap (f . g) (h . j) == dimap g h . dimap f j" profunctorFunctionComposition [-2, 0, 3]
  ]

categoryTopic :: IO [Bool]
categoryTopic = do
  putStrLn "Category oracles: base arrows, comonads, FunctionLike, and Profunctor"
  mapM runAxiomRow $ categoryAxioms <> comonadAxioms <> functionLikeAxioms <> profunctorAxioms
