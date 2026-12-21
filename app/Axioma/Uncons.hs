-- | Uncons oracles: token observation boundaries, stream coalgebras, and the
-- list Cons/Snoc construction interfaces.
--
-- Each witness pins a boundary the representations expose: list exhaustion
-- reports @That []@ rather than a final token, a singleton reports the token
-- with an empty tail, a stream never reports @This@ or @That@, and
-- Cons/Snoc round trips agree with the list order.
module Axioma.Uncons
  ( unconsTopic,
  )
where

import Circuit.Axioma.Test (Axiom, Verbosity (..), assert, checkAxiom)
import Circuit.Uncons
import Control.Monad (when)
import Data.These (These (..))

-- | List observation boundaries: empty, singleton, and multi-token.
listUnconsOk :: Bool
listUnconsOk =
  (uncons ([] :: [Int]) :: These Int [Int]) == That []
    && (uncons ([1] :: [Int]) :: These Int [Int]) == These 1 []
    && (uncons ([1, 2, 3] :: [Int]) :: These Int [Int]) == These 1 [2, 3]
    && (uncons ("abc" :: String) :: These Char String) == These 'a' "bc"

-- | A coinductive stream has no boundary: every observation is @These@ and
-- the tail continues. Reading four tokens pins the sequence and step.
streamUnconsOk :: Bool
streamUnconsOk =
  observeN 4 (nats 0) == [0, 1, 2, 3]
    && case (uncons (nats 0) :: These Int (Stream Int)) of
      These x rest -> x == 0 && observeN 2 rest == [1, 2]
      _ -> False
  where
    nats :: Int -> Stream Int
    nats n = Stream n (nats (n + 1))
    observeN :: Int -> Stream Int -> [Int]
    observeN 0 _ = []
    observeN k s = case (uncons s :: These Int (Stream Int)) of
      These x rest -> x : observeN (k - 1) rest
      This x -> [x]
      That _ -> []

-- | Cons constructs by prepending from the right fold; consNil is the empty
-- list and the left identity of cons.
consOk :: Bool
consOk =
  (foldr (cons :: Char -> String -> String) (consNil @String @Char) "abc" :: String) == "abc"
    && (consNil @String @Char) == ""
    && (foldr (cons :: Char -> String -> String) (consNil @String @Char) ([] :: String) :: String) == ""

-- | Snoc appends from the left fold; snocNil is the empty list and the right
-- identity of snoc.
snocOk :: Bool
snocOk =
  (foldl (snoc :: String -> Char -> String) (snocNil @String @Char) "abc" :: String) == "abc"
    && (snocNil @String @Char) == ""
    && (snoc "ab" 'c' :: String) == "abc"
    && (snoc ([] :: String) 'x' :: String) == "x"

-- | Construction and observation round trip on every boundary input; a swap
-- between the left and right constructions breaks at least one case.
consSnocRoundTripOk :: Bool
consSnocRoundTripOk =
  all roundTrips [[], "a", "ab", "abcd"]
  where
    roundTrips :: String -> Bool
    roundTrips xs =
      foldr (cons :: Char -> String -> String) (consNil @String @Char) xs
        == foldl (snoc :: String -> Char -> String) (snocNil @String @Char) xs
        && observeAll xs == xs
    observeAll :: String -> String
    observeAll s0 = go s0
      where
        go s = case (uncons s :: These Char String) of
          That [] -> []
          That _ -> []
          These c rest -> c : go rest
          This c -> [c]

unconsAxioms :: [Axiom]
unconsAxioms =
  [ assert "list uncons reports exhaustion as That [] and a singleton as These x []" listUnconsOk,
    assert "stream uncons never ends: four observations are These and follow the step" streamUnconsOk,
    assert "Cons prepends from a right fold and consNil is its identity" consOk,
    assert "Snoc appends from a left fold and snocNil is its identity" snocOk,
    assert "Cons and Snoc construct the same list and Uncons observes it back" consSnocRoundTripOk
  ]

unconsTopic :: Verbosity -> IO [Bool]
unconsTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Uncons oracles: observation boundaries, streams, and construction"
  mapM (checkAxiom verbosity) unconsAxioms
