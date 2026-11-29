module Axioma.Linear
  ( linearTopic,
  )
where

import Axioma.Common (Verbosity (..), checkAxiom)
import Circuit.Axioma.Test (Axiom (..), assert)
import Circuit.Category (K (..), id, (.))
import Circuit.Linear
import Circuit.Tensor (SemiTensor (..), Unital (..))
import Circuit.Traced (Assoc (..))
import Control.Monad (when)
import Data.Functor.Identity (Identity (..))
import Data.Void (Void)
import Prelude hiding (id, (.))

parIdentity :: Either Int Bool -> Bool
parIdentity x = parP (id :: Int -> Int) (id :: Bool -> Bool) x == x

parComposition :: Either Int Bool -> Bool
parComposition x =
  parP ((+ 1) . (* 2)) (not . not) x
    == (parP (+ 1) not . parP (* 2) not) x

parKComposition :: Either Int Bool -> Bool
parKComposition x =
  runIdentity (runK (parP f g . parP h k) x)
    == runIdentity (runK (parP (f . h) (g . k)) x)
  where
    f = K (pure . (+ 1)) :: K Identity Int Int
    g = K (pure . not) :: K Identity Bool Bool
    h = K (pure . (* 2)) :: K Identity Int Int
    k = K (pure . not) :: K Identity Bool Bool

leftUnitor :: Int -> Bool
leftUnitor a =
  unitlP (unitlP' a :: Either Void Int) == a

leftUnitorInverse :: Either Void Int -> Bool
leftUnitorInverse x =
  (unitlP' (unitlP x) :: Either Void Int) == x

rightUnitor :: Int -> Bool
rightUnitor a =
  unitrP (unitrP' a :: Either Int Void) == a

rightUnitorInverse :: Either Int Void -> Bool
rightUnitorInverse x =
  (unitrP' (unitrP x) :: Either Int Void) == x

leftDistributor :: ((Int, Either Bool Char), Either (Int, Bool) Char) -> Bool
leftDistributor (input, expected) = affineDistL input == expected

rightDistributor :: ((Either Bool Char, Int), Either Bool (Char, Int)) -> Bool
rightDistributor (input, expected) = affineDistR input == expected

curryUncurry :: (Int, Bool) -> Bool
curryUncurry input =
  uncurryL (curryL f) input == f input
  where
    f (n, b) = if b then n + 1 else negate n

uncurryCurry :: (Int, Bool) -> Bool
uncurryCurry (a, b) =
  curried a b == g a b
  where
    g n p = if p then show n else show (negate n)
    h = uncurryL g :: (Int, Bool) -> String
    curried = curryL h :: Int -> Bool -> String

evalCurry :: (Int, Bool) -> Bool
evalCurry (a, b) =
  evalLinear (b, curryL f a) == f (a, b)
  where
    f (n, p) = if p then n * 2 else n - 3

lolliIdentity :: (Int -> Int) -> Int -> Bool
lolliIdentity f a = implicationId f a == f a
  where
    implicationId = lolli @(,) @(->) @Int @Int f

copyLeftCounit :: Int -> Bool
copyLeftCounit a = unitl (tensor discard id (copy a)) == a
  where
    copy = copyE @(,) @(->) @Int
    discard = weaken @(,) @(->) @Int

copyRightCounit :: Int -> Bool
copyRightCounit a = unitr (tensor id discard (copy a)) == a
  where
    copy = copyE @(,) @(->) @Int
    discard = weaken @(,) @(->) @Int

copyCoassociativity :: Int -> Bool
copyCoassociativity a =
  assoc (tensor copy id (copy a)) == tensor id copy (copy a)
  where
    copy = copyE @(,) @(->) @Int

whyNotLeftUnit :: [Int] -> Bool
whyNotLeftUnit xs = merge (parP zero id (unitlP' xs :: Either Void [Int])) == xs
  where
    merge = mergeE @(,) @Either @(->) @Int
    zero = zeroE @(,) @Either @(->) @Int

whyNotRightUnit :: [Int] -> Bool
whyNotRightUnit xs = merge (parP id zero (unitrP' xs :: Either [Int] Void)) == xs
  where
    merge = mergeE @(,) @Either @(->) @Int
    zero = zeroE @(,) @Either @(->) @Int

whyNotAssociativity :: Either (Either [Int] [Int]) [Int] -> Bool
whyNotAssociativity x =
  (merge . parP merge id) x == (merge . parP id merge . assoc) x
  where
    merge = mergeE @(,) @Either @(->) @Int

parAxioms :: [Axiom]
parAxioms =
  [ Axiom "functor identity" "parP id id == id at Either" parIdentity [Left (-2), Left 3, Right False, Right True],
    Axiom "functor composition" "parP (f . h) (g . k) == parP f g . parP h k" parComposition [Left (-2), Left 3, Right False, Right True],
    Axiom "K functor composition" "parP preserves composition at K Identity" parKComposition [Left (-2), Left 3, Right False, Right True],
    Axiom "left unitor" "unitlP . unitlP' == id" leftUnitor [-2, 0, 3],
    Axiom "left unitor inverse" "unitlP' . unitlP == id on Either Void Int" leftUnitorInverse [Right (-2), Right 0, Right 3],
    Axiom "right unitor" "unitrP . unitrP' == id" rightUnitor [-2, 0, 3],
    Axiom "right unitor inverse" "unitrP' . unitrP == id on Either Int Void" rightUnitorInverse [Left (-2), Left 0, Left 3]
  ]

distributorAxioms :: [Axiom]
distributorAxioms =
  [ Axiom
      "affine left distribution"
      "affineDistL preserves the left pair and discards it on the right"
      leftDistributor
      [ ((0, Left False), Left (0, False)),
        ((2, Left True), Left (2, True)),
        ((3, Right 'x'), Right 'x'),
        ((-1, Right 'z'), Right 'z')
      ],
    Axiom
      "affine right distribution"
      "affineDistR preserves the right pair and discards it on the left"
      rightDistributor
      [ ((Left False, 0), Left False),
        ((Left True, 2), Left True),
        ((Right 'x', 3), Right ('x', 3)),
        ((Right 'z', -1), Right ('z', -1))
      ]
  ]

lolliAxioms :: [Axiom]
lolliAxioms =
  [ Axiom "curry/uncurry" "uncurryL . curryL == id" curryUncurry [(-2, False), (-2, True), (3, False), (3, True)],
    Axiom "uncurry/curry" "curryL . uncurryL == id pointwise" uncurryCurry [(-2, False), (-2, True), (3, False), (3, True)],
    Axiom "evaluation" "evalLinear (b, curryL f a) == f (a, b)" evalCurry [(-2, False), (-2, True), (3, False), (3, True)],
    Axiom "implication identity" "lolli f == id on the implication object" (lolliIdentity (+ 1)) [-2, 0, 3]
  ]

exponentialAxioms :: [Axiom]
exponentialAxioms =
  [ Axiom "bang left counit" "unitl . tensor weaken id . copyE == id" copyLeftCounit [-2, 0, 3],
    Axiom "bang right counit" "unitr . tensor id weaken . copyE == id" copyRightCounit [-2, 0, 3],
    Axiom "bang coassociativity" "assoc . tensor copyE id . copyE == tensor id copyE . copyE" copyCoassociativity [-2, 0, 3],
    Axiom "whyNot left unit" "mergeE . parP zeroE id . unitlP' == id" whyNotLeftUnit [[], [0], [1, -2, 3]],
    Axiom "whyNot right unit" "mergeE . parP id zeroE . unitrP' == id" whyNotRightUnit [[], [0], [1, -2, 3]],
    Axiom
      "whyNot associativity"
      "mergeE regrouping is invariant on empty and nonempty lists"
      whyNotAssociativity
      [ Left (Left []),
        Left (Left [1, 2]),
        Left (Right []),
        Left (Right [3]),
        Right [],
        Right [-1, 4]
      ],
    assert "whyNot introduction is a singleton, not an empty or repeated list" (introduce @(,) @(->) @Int 3 == [3])
  ]

linearTopic :: Verbosity -> IO [Bool]
linearTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Linear oracles: Par, distributors, internal hom, and exponentials"
  mapM (checkAxiom verbosity) $ parAxioms <> distributorAxioms <> lolliAxioms <> exponentialAxioms
