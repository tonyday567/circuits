{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TypeApplications #-}

-- | Compile and run the canonical readme/SKILL examples, checking the documented outputs.
module Main (main) where

import Circuit.Bimonoid (Copy (..), Dagger (..), Discard (..), Merge (..), Zero (..), dagger)
import Circuit.Category (id, (.), (.>))
import Circuit.Channel (Channel (..), Moore, Step (..), fold, foldM, scan, scanM, stepAsKnot)
import Circuit.Hyper (Hyper, HyperA (..), encode, observe, runHyper)
import Circuit.Net (Net, copyNet, melt, mergeNet, parNet)
import Circuit.Shared (Pick (..), Schedule (..), Shared (..))
import Circuit.Syntax (Layer (..), Syntax (Lift), eval)
import Circuit.Tensor (Bias (..), SemiTensor (tensor), Symmetric (braid), innerSwap)
import Circuit.Trace (FreeTrace, Knot (..))
import Circuit.Traced (assoc', outerSwap, trace)
import Data.These (These (..))
import Prelude hiding (id, (.))

assertEqual :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEqual name actual expected
  | actual == expected = putStrLn ("PASS " <> name)
  | otherwise =
      error
        ( name
            <> ": expected "
            <> show expected
            <> ", got "
            <> show actual
        )

main :: IO ()
main = do
  let -- readme: A first machine
      counter = Channel (uncurry (+)) (\n -> ((), n)) :: Moore (,) Int (->) Int Int
      -- readme: One window, two kinds of run
      win :: ([Int], Int) -> ([Int], [Int])
      win (ns, i) = (i : ns, take 3 (i : ns))
      window = Channel (\(ns, i) -> i : ns) (\ns -> ((), take 3 ns)) :: Moore (,) [Int] (->) Int [Int]
      windowStep = Step (\(ns, i) -> (i : ns, take 3 (i : ns))) :: Step (,) (,) [Int] [Int] (->) Int [Int]
      -- SKILL: hidden feedback
      knot = Knot (\ ~(ns, ()) -> (0 : ns, take 3 ns)) :: Knot (,) (->) () [Int]
      -- readme/SKILL: encode/observe bridge
      encoded = encode (Lift (+ 1) :: FreeTrace (,) (->) Int Int)
      -- readme ladder: inspectable wiring and layers
      winTrace = trace (Lift win) :: FreeTrace (,) (->) Int [Int]
      netFanIn = copyNet .> parNet (Lift (+ 1)) (Lift (* 2)) .> mergeNet :: Net (,) (->) Int Int
      doubled = merge (copy (5 :: Int) :: (Int, Int))
      d = Dagger (+ 1) (subtract 1) :: Dagger (->) Int Int
      sharedL = (\(s, a) -> (s + a, "f")) :: (Int, Int) -> (Int, String)
      sharedR = (\(s, c) -> (s * c, "g")) :: (Int, Int) -> (Int, String)
      leftFirst = Schedule (\s -> (s, Both LeftFirst))
      rightFirst = Schedule (\s -> (s, Both RightFirst))
      netCopy = copyNet :: Net (,) (->) Int (Int, Int)

  assertEqual "readme counter scanM" (scanM 0 counter [1, 2, 3]) [0, 1, 3, 6]
  assertEqual "readme counter foldM" (foldM 0 counter [1, 2, 3]) 6
  assertEqual "readme counter empty scanM" (scanM 0 counter []) [0]
  assertEqual "readme counter empty foldM" (foldM 0 counter []) 0
  assertEqual "Haddock counter scan" (scan 0 counter [1, 1, 1]) [0, 1, 2, 3]
  assertEqual "Haddock counter fold" (fold 0 counter [1, 1, 1]) 3
  assertEqual
    "readme window scanM"
    (scanM [] window [1, 2, 3, 4])
    [[], [1], [2, 1], [3, 2, 1], [4, 3, 2]]
  assertEqual "readme window trace" (trace win 7) [7, 7, 7]
  assertEqual "readme stepAsKnot loop" (run (stepAsKnot windowStep) 7) [7, 7, 7]
  assertEqual "readme braid" (braid (3, 4) :: (Int, Int)) (4, 3)
  assertEqual "readme outerSwap" (outerSwap (1, (2, 3)) :: (Int, (Int, Int))) (2, (1, 3))
  assertEqual
    "readme innerSwap"
    (innerSwap ((1, 2), 3 :: Int) :: ((Int, Int), Int))
    ((1, 3), 2)
  assertEqual
    "readme innerSwap decomposition"
    ((braid .> outerSwap .> assoc') ((1, 2), 3 :: Int) :: ((Int, Int), Int))
    ((1, 3), 2)
  assertEqual "readme encode/observe" (observe encoded 41) 42
  assertEqual "SKILL counter scanM" (scanM 0 counter [1, 1, 1]) [0, 1, 2, 3]
  assertEqual "SKILL counter foldM" (foldM 0 counter [1, 1, 1]) 3
  assertEqual "SKILL counter empty scanM" (scanM 0 counter []) [0]
  assertEqual "SKILL window scanM" (scanM [] window [1, 2, 3, 4]) [[], [1], [2, 1], [3, 2, 1], [4, 3, 2]]
  assertEqual "SKILL window trace" (trace win 7) [7, 7, 7]
  assertEqual "SKILL knot run" (run knot ()) [0, 0, 0]
  assertEqual "SKILL tensor" (tensor ((+ 1) :: Int -> Int) ((* 2) :: Int -> Int) (3, 4)) (4, 8)
  assertEqual "SKILL braid" (braid (3, 4) :: (Int, Int)) (4, 3)
  assertEqual "SKILL outerSwap" (outerSwap (1, (2, 3)) :: (Int, (Int, Int))) (2, (1, 3))
  assertEqual
    "SKILL innerSwap"
    (innerSwap ((1, 2), 3 :: Int) :: ((Int, Int), Int))
    ((1, 3), 2)
  assertEqual "SKILL encode/observe" (observe encoded 41) 42
  assertEqual "readme ladder FreeTrace window" (eval winTrace 7) [7, 7, 7]
  assertEqual "readme ladder Net fan-in" (run netFanIn 5) 16
  assertEqual "readme ladder melt fan-in" (eval (melt netFanIn) 5) 16
  assertEqual "readme ladder bimonoid copy/merge" doubled 10
  assertEqual "readme ladder Dagger forward" (front d 5) 6
  assertEqual "readme ladder Dagger backward" (back d 6) 5
  assertEqual "readme ladder Dagger involution" (front (dagger d) 6) 5
  assertEqual "readme ladder discard type application" (discard @(,) (5 :: Int)) ()
  assertEqual "readme ladder zero type application" (zero @(,) () :: Int) 0
  assertEqual "readme ladder shared leftFirst" (sharedBy leftFirst sharedL sharedR (1, (2, 3))) (9, These "f" "g")
  assertEqual "readme ladder shared rightFirst" (sharedBy rightFirst sharedL sharedR (1, (2, 3))) (5, These "f" "g")
  assertEqual "readme ladder runHyper" (runHyper (HyperA (\_ -> 42 :: Int) :: Hyper Int Int)) 42
  assertEqual "readme ladder bind unit Net" (run netCopy 5) (5, 5)
  assertEqual "readme ladder bind unit folded" (run (bind unit netCopy :: Net (,) (->) Int (Int, Int)) 5) (5, 5)
  putStrLn "All readme/SKILL canonical examples passed."
