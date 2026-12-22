{-# LANGUAGE ScopedTypeVariables #-}

-- | Function-corner lens oracles: laws and the four-type orientation witness.
module Axioma.Lens
  ( lensTopic,
  )
where

import Axioma.Run (runAxiomRow)
import Circuit.Axioma.Test (Axiom, axiom)
import Circuit.Channel (Channel (..), Lens, Step (..), applyLens, asVanLaarhoven, composeLens, idLens, lens, uniformLens)
import Data.Functor.Const (Const (..))
import Data.Functor.Identity (Identity (..))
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

-- | The last replacement wins (put-put), with explicit anchors rather than
-- comparing two applications of the same update section.
lensLastReplacementWins :: (Int, Int, Int, Int) -> Bool
lensLastReplacementWins (s0, s1, b1, b2) =
  let s = (s0, s1)
      (_, put) = applyLens firstLens s
   in put b1 == (b1, s1) && put b2 == (b2, s1)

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
explicitF = Channel (uncurry updateF) (\n -> (n, even n))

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

-- | The lens corner as a fused step: fanout the package, so the view reads the
-- old channel while the update produces the fresh one. This reduction moved
-- here from "Circuit.Channel" with the API trim; the generic spelling (copy,
-- innerSwap, discard, unitl) is in "Axioma.Machine", where it is witnessed as
-- the same fanout.
lensAsStep :: Lens ch ch' (->) i o -> Step (,) (,) ch ch' (->) i o
lensAsStep (Channel update view) = Step (\(ch, i) -> (update (ch, i), snd (view ch)))

witnessLensAsStep :: (Int, Char) -> Bool
witnessLensAsStep p@(s, i) =
  case lensAsStep witnessF of
    Step k -> k p == (updateF s i, viewF s)

-- * Echo: emit carries the channel it read

echoEmit :: Int -> Bool
echoEmit s =
  let l = witnessF
      u = uniformLens (+ 1) (subtract 1) :: Lens Int Int (->) Int Int
   in fst (emit l s) == s
        && snd (emit l s) == viewF s
        && fst (emit u s) == s
        && snd (emit u s) == s + 1

echoExplicit :: Int -> Bool
echoExplicit s = emit explicitF s == (s, even s)

-- * Category on pairs: identity and associativity, including type change

assocFour :: Int -> Bool
assocFour s =
  let (a, putA) = applyLens (composeLens (composeLens h' witnessG) witnessF) s
      (b, putB) = applyLens (composeLens h' (composeLens witnessG witnessF)) s
   in a == b && putA () == putB ()

-- | Third lens in the type-changing chain @Int -> Bool -> Char -> Integer ->
-- Double@: view a parity letter, ignore the unit input.
h' :: Lens Integer Double (->) () Char
h' = lens (\n -> if even n then 'E' else 'O') (\_ () -> 0.5)

-- * van Laarhoven bridge

vlGet :: Lens s t (->) b a -> s -> a
vlGet l s = getConst (asVanLaarhoven l Const s)

vlSet :: Lens s t (->) b a -> s -> b -> t
vlSet l s b = runIdentity (asVanLaarhoven l (const (Identity b)) s)

vlIdentity :: Bool
vlIdentity =
  vlGet (idLens :: Lens Int Int (->) Int Int) 7 == 7
    && vlSet (idLens :: Lens Int Int (->) Int Int) 7 9 == 9

vlComposeGet :: Int -> Bool
vlComposeGet s = vlGet (composeLens witnessG witnessF) s == vlGet witnessG (vlGet witnessF s)

vlComposeSet :: (Int, Double) -> Bool
vlComposeSet (s, d) =
  vlSet (composeLens witnessG witnessF) s d
    == vlSet witnessF s (vlSet witnessG (vlGet witnessF s) d)

vlAgreesWithApply :: Int -> Bool
vlAgreesWithApply s =
  let (o, put) = applyLens witnessF s
   in vlGet witnessF s == o && vlSet witnessF s 'q' == put 'q'

lensAxioms :: [Axiom]
lensAxioms =
  [ axiom "lens right identity" "composeLens f id == f through view and update" lensRightIdentity [-2, 0, 3],
    axiom "lens left identity" "composeLens id f == f through view and update" lensLeftIdentity [-2, 0, 3],
    axiom "lens associativity" "function-corner lens composition associates" lensAssociativity [-2, 0, 3],
    axiom "lens get-put" "put (get s) == s for the first-component lens" lensGetPut [(a, b) | a <- [-1, 0, 4], b <- [2, 5]],
    axiom "lens view-after-put" "viewing after a put observes the replacement" lensViewAfterPut [(a, b, c) | a <- [-1, 0], b <- [2, 5], c <- [-3, 7]],
    axiom "lens last-replacement-wins" "put (put s b1) b2 == put s b2" lensLastReplacementWins [(a, b, c, d) | a <- [-1, 0], b <- [2], c <- [-3, 7], d <- [1, 9]],
    axiom "uniform lens" "uniformLens update ignores the source channel" uniformLensLaw [-2, 0, 5],
    axiom "four-type lens construction" "lens view update equals the explicit Channel update/view" witnessConstruction [(0, 'a'), (3, 'x'), (5, 'z'), (2, 'q')],
    axiom "four-type applyLens" "applyLens returns the view and the update section" witnessApply [-2, 0, 3],
    axiom "four-type composeLens" "composed lens matches manual two-stage view and update" witnessCompose [(0, 1.5), (3, 2.5), (5, 0.0), (2, 10.0)],
    axiom "four-type lensAsStep" "lensAsStep observes the old channel" witnessLensAsStep [(0, 'a'), (3, 'x'), (5, 'z'), (2, 'q')],
    axiom "echo emit" "emit returns the channel it read beside the view" echoEmit [-2, 0, 5],
    axiom "echo explicit" "an explicit echo Channel matches the echo form" echoExplicit [-1, 0, 4],
    axiom "category four-type associativity" "composition associates across a type change" assocFour [-2, 0, 3],
    axiom "van Laarhoven identity" "asVanLaarhoven idLens is identity up to fmap id" (const vlIdentity) [()],
    axiom "van Laarhoven compose view" "composed views read through both lenses" vlComposeGet [-2, 0, 3],
    axiom "van Laarhoven compose set" "composed sets thread back through both lenses" vlComposeSet [(s, d) | s <- [-2, 0, 3], d <- [0.0, 1.5, 10.0]],
    axiom "van Laarhoven agrees with applyLens" "get/set through the bridge match applyLens" vlAgreesWithApply [-2, 0, 3]
  ]

lensTopic :: IO [Bool]
lensTopic = do
  putStrLn "Lens oracles: function-corner lens helpers, laws, and orientation witness"
  mapM runAxiomRow lensAxioms
