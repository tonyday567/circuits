{-# LANGUAGE ScopedTypeVariables #-}

-- | Function-corner lens oracles: laws, the four-type orientation witness, and
-- the monomial universal pairing.
module Axioma.Lens
  ( lensTopic,
  )
where

import Circuit.Axioma.Test (Axiom (..), Verbosity (..), checkAxiom)
import Circuit.Channel (Channel (..), Lens, Step (..), applyLens, composeLens, lens, lensAsStep, uniformLens)
import Control.Monad (when)
import Prelude

-- * Lens laws

f, g, h :: Lens Int Int (->) Int Int
f = lens (* 2) (\s b -> s + b)
g = lens (+ 3) (\s b -> s * b)
h = lens (\s -> s - 1) (\s b -> s - b)

sameLens :: Lens Int Int (->) Int Int -> Lens Int Int (->) Int Int -> Int -> Bool
sameLens m n s =
  let (a, putM) = applyLens m s
      (b, putN) = applyLens n s
   in a == b && all (\d -> putM d == putN d) [-2, 0, 3]

idLens :: Lens Int Int (->) Int Int
idLens = lens id (\_ b -> b)

lensRightIdentity :: Int -> Bool
lensRightIdentity = sameLens (composeLens f idLens) f

lensLeftIdentity :: Int -> Bool
lensLeftIdentity = sameLens (composeLens idLens f) f

lensAssociativity :: Int -> Bool
lensAssociativity = sameLens (composeLens (composeLens h g) f) (composeLens h (composeLens g f))

-- | A lawful lens: get the first component, replace it.
firstLens :: Lens (Int, Int) (Int, Int) (->) Int Int
firstLens = lens fst (\(_, b) a -> (a, b))

lensGetPut :: (Int, Int) -> Bool
lensGetPut s =
  let (a, put) = applyLens firstLens s
   in put a == s

-- | Viewing after a put observes the replacement (put-get).
lensViewAfterPut :: (Int, Int, Int) -> Bool
lensViewAfterPut (s0, s1, b) =
  let s = (s0, s1)
      (_, put) = applyLens firstLens s
   in fst (applyLens firstLens (put b)) == b

-- | The last replacement wins (put-put).
lensLastReplacementWins :: (Int, Int, Int, Int) -> Bool
lensLastReplacementWins (s0, s1, b1, b2) =
  let s = (s0, s1)
      (_, put) = applyLens firstLens s
   in put b2 == snd (applyLens firstLens (put b1)) b2

uniformLensLaw :: Int -> Bool
uniformLensLaw s =
  let l = uniformLens (+ 1) (subtract 1) :: Lens Int Int (->) Int Int
      (a, put) = applyLens l s
   in a == s + 1 && all (\b -> put b == b - 1) [-2, 0, 5]

-- * Four distinct types: s = Int, t = String, i = Char, o = Bool

viewF :: Int -> Bool
viewF = even

updateF :: Int -> Char -> String
updateF n c = replicate n c

witnessF :: Lens Int String (->) Char Bool
witnessF = lens viewF updateF

explicitF :: Lens Int String (->) Char Bool
explicitF = Channel (uncurry updateF) (\n -> ((), even n))

witnessConstruction :: (Int, Char) -> Bool
witnessConstruction p =
  case (witnessF, explicitF) of
    (Channel u v, Channel u' v') -> u p == u' p && v (fst p) == v' (fst p)

witnessApply :: Int -> Bool
witnessApply n =
  let (o, put) = applyLens witnessF n
   in o == viewF n && all (\c -> put c == updateF n c) "xy"

-- Second lens for composition: ch = Bool, ch' = Char, input Double, output Integer.

viewG :: Bool -> Integer
viewG b = if b then 1 else 0

updateG :: Bool -> Double -> Char
updateG b x = if b || x == 0 then 'T' else 'F'

witnessG :: Lens Bool Char (->) Double Integer
witnessG = lens viewG updateG

witnessCompose :: (Int, Double) -> Bool
witnessCompose (s, d) =
  let (o, put) = applyLens (composeLens witnessG witnessF) s
   in o == viewG (viewF s) && put d == updateF s (updateG (viewF s) d)

witnessLensAsStep :: (Int, Char) -> Bool
witnessLensAsStep p@(s, i) =
  case lensAsStep witnessF of
    Step k -> k p == (updateF s i, viewF s)

-- * Monomial universal pairing: a pairing is a pair lens

pairLens :: Lens (Int, Int) (Int, Int) (->) () ()
pairLens = lens (const ()) (\(a, o) () -> (a + o, o * 2))

toMealy :: Lens (a, o) (da, i) (->) () () -> (a, o) -> (da, i)
toMealy l s = snd (applyLens l s) ()

fromMealy :: ((a, o) -> (da, i)) -> Lens (a, o) (da, i) (->) () ()
fromMealy k = lens (const ()) (\s () -> k s)

pairingRoundTrip :: (Int, Int) -> Bool
pairingRoundTrip s = toMealy (fromMealy (toMealy pairLens)) s == toMealy pairLens s

lensAxioms :: [Axiom]
lensAxioms =
  [ Axiom "lens right identity" "composeLens f id == f through view and update" lensRightIdentity [-2, 0, 3],
    Axiom "lens left identity" "composeLens id f == f through view and update" lensLeftIdentity [-2, 0, 3],
    Axiom "lens associativity" "function-corner lens composition associates" lensAssociativity [-2, 0, 3],
    Axiom "lens get-put" "put (get s) == s for the first-component lens" lensGetPut [(a, b) | a <- [-1, 0, 4], b <- [2, 5]],
    Axiom "lens view-after-put" "viewing after a put observes the replacement" lensViewAfterPut [(a, b, c) | a <- [-1, 0], b <- [2, 5], c <- [-3, 7]],
    Axiom "lens last-replacement-wins" "put (put s b1) b2 == put s b2" lensLastReplacementWins [(a, b, c, d) | a <- [-1, 0], b <- [2], c <- [-3, 7], d <- [1, 9]],
    Axiom "uniform lens" "uniformLens update ignores the source channel" uniformLensLaw [-2, 0, 5],
    Axiom "four-type lens construction" "lens view update equals the explicit Channel update/view" witnessConstruction [(0, 'a'), (3, 'x'), (5, 'z'), (2, 'q')],
    Axiom "four-type applyLens" "applyLens returns the view and the update section" witnessApply [-2, 0, 3],
    Axiom "four-type composeLens" "composed lens matches manual two-stage view and update" witnessCompose [(0, 1.5), (3, 2.5), (5, 0.0), (2, 10.0)],
    Axiom "four-type lensAsStep" "lensAsStep observes the old channel" witnessLensAsStep [(0, 'a'), (3, 'x'), (5, 'z'), (2, 'q')]
  ]

pairingAxioms :: [Axiom]
pairingAxioms =
  [ Axiom "monomial universal pairing" "a pairing is a pair lens; toMealy/fromMealy are inverse uncurrying" pairingRoundTrip [(1, 2), (0, 0), (-3, 5)]
  ]

lensTopic :: Verbosity -> IO [Bool]
lensTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Lens oracles: function-corner lens helpers, laws, orientation witness, and the monomial universal pairing"
  mapM (checkAxiom verbosity) (lensAxioms <> pairingAxioms)
