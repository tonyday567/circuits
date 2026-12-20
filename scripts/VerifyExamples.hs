{-# LANGUAGE OverloadedStrings #-}

-- | Compile and run the canonical readme/SKILL examples, checking the documented outputs.
module Main (main) where

import Circuit.Category (id, (.), (.>))
import Circuit.Channel (Channel (..), Moore, Step (..), fold, foldM, scan, scanM, stepAsKnot)
import Circuit.Hyper (encode, observe)
import Circuit.Syntax (Layer (..), Syntax (Lift))
import Circuit.Tensor (SemiTensor (tensor), Symmetric (braid), innerSwap)
import Circuit.Trace (FreeTrace, Knot (..))
import Circuit.Traced (assoc', outerSwap, trace)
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
  putStrLn "All readme/SKILL canonical examples passed."
