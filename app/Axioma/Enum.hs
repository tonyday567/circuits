-- | Finite enumeration helpers for the circuits Axioma topics.
--
-- These helpers live with the clients that use them rather than in
-- "Circuit.Axioma.Test". Names and the corrected empty-domain contract are
-- preserved.
module Axioma.Enum
  ( enumFunctions,
    enumCartesian,
    allBoolFns,
    pairBoolFns,
    pairDoubleFns,
    enumTopic,
  )
where

import Axioma.Run (runAxiomRow)
import Circuit.Axioma.Test (Axiom, assert)
import Control.Monad (replicateM)
import Data.Maybe (fromMaybe)

-- | Enumerate all functions from a finite domain to a finite codomain.
--
-- The domain list is the exhaustive finite enumeration of the domain, so the
-- result has cardinality @|codomain| ^ |domain|@ — including @n^0 = 1@ and
-- @0^0 = 1@. An empty domain returns a singleton function (an empty case over
-- the uninhabited argument, since no listed input exists) for every codomain,
-- including @[]@. A nonempty domain with an empty codomain returns @[]@.
enumFunctions :: (Eq a) => [a] -> [b] -> [a -> b]
enumFunctions [] _ = [emptyFunction]
enumFunctions _ [] = []
enumFunctions domain codomain@(defaultVal : _) =
  map
    (\vals x -> fromMaybe defaultVal (lookup x (zip domain vals)))
    (replicateM (length domain) codomain)

-- | The unique function from an empty type, by empty case.
emptyFunction :: a -> b
emptyFunction x = case x of {}

-- | Cartesian product of two lists.
enumCartesian :: [a] -> [b] -> [(a, b)]
enumCartesian xs ys = [(x, y) | x <- xs, y <- ys]

-- | All functions from a finite bounded enumerable type to 'Bool'.
--
-- The truth-table width is computed in widened 'Integer' arithmetic from
-- @maxBound@ and @minBound@, and each value is indexed relative to
-- @fromEnum minBound@. A negative-based or nonzero-singleton enumeration
-- therefore works, while an invalid range or a range too wide for list
-- indexing fails explicitly instead of overflowing 'Int'. The enumeration
-- itself is lazy: taking a prefix and applying those functions does not force
-- the full table of functions.
allBoolFns :: forall a. (Bounded a, Enum a) => [a -> Bool]
allBoolFns =
  map (\bits a -> bits !! offset a) (replicateM width [False, True])
  where
    lo, hi :: Integer
    lo = toInteger (fromEnum (minBound :: a))
    hi = toInteger (fromEnum (maxBound :: a))
    widthInteger :: Integer
    widthInteger = hi - lo + 1
    width :: Int
    width
      | widthInteger <= 0 =
          error "allBoolFns: invalid Bounded Enum range (minBound > maxBound)"
      | widthInteger > toInteger (maxBound :: Int) =
          error "allBoolFns: Bounded Enum range too wide for list indexing"
      | otherwise = fromInteger widthInteger
    offset :: a -> Int
    offset x =
      let i = toInteger (fromEnum x) - lo
       in if i < 0 || i >= widthInteger
            then error "allBoolFns: enumeration value outside minBound..maxBound"
            else fromInteger i

-- | All functions on pairs drawn from the supplied finite enumeration.
--
-- The truth tables are indexed by the supplied values, so singleton and
-- non-contiguous enumerations remain total.
pairBoolFns :: forall b. (Eq b) => [b] -> [(b, b) -> Bool]
pairBoolFns bs = enumFunctions (enumCartesian bs bs) [False, True]

-- | Boolean-valued pair functions rendered as {0,1}-valued 'Double' functions.
pairDoubleFns :: (Eq b) => [b] -> [(b, b) -> Double]
pairDoubleFns bs = map (\k p -> if k p then 1 else 0) (pairBoolFns bs)

-- | The finite-enumeration oracles: cardinality @|codomain|^|domain|@ and the
-- empty-domain contract @0^0 = 1@. These rows moved here from @Axioma.Post@,
-- which held them while the enum helpers had no topic of their own; they do
-- not test posts.
enumAxioms :: [Axiom]
enumAxioms =
  [ assert
      "enumFunctions cardinality is |codomain|^|domain|, including one empty-domain function and 0^0 = 1"
      ( length (enumFunctions ([] :: [Int]) [True, False]) == 1
          && length (enumFunctions ([] :: [Int]) ([] :: [Int])) == 1
          && length (enumFunctions [False, True] ([] :: [Int])) == 0
          && length (enumFunctions [()] [True, False]) == 2
          && length (enumFunctions [False, True] [False, True]) == 4
      ),
    assert
      "pair function enumerators follow the empty-domain cardinality (0 -> 1)"
      ( length (pairBoolFns ([] :: [Int])) == 1
          && length (pairDoubleFns ([] :: [Int])) == 1
          && length (pairBoolFns "a") == 2
          && length (pairBoolFns "ac") == 16
          && length (pairDoubleFns "ac") == 16
      )
  ]

enumTopic :: IO [Bool]
enumTopic = do
  putStrLn "Enum oracles: finite function enumeration cardinality"
  mapM runAxiomRow enumAxioms
