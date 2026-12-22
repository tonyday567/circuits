-- | Uncons oracles: token observation boundaries, stream coalgebras, and the
-- list Cons/Snoc construction interfaces.
--
-- Each witness pins a boundary the representations expose: list exhaustion
-- reports @That []@ rather than a final token, a singleton reports the token
-- with an empty tail, a stream never reports @This@ or @That@, and
-- Cons/Snoc round trips agree with the list order.
--
-- The tape witnesses carry the runner's Lens-shaped reading: the machine loop
-- over an observable container is the standard traversal, so @tape@ (which is
-- @mapAccumL@), @mapAccumL@ itself, @traverse@ in @State@ and a recursion over
-- @uncons@ all agree on empty, singleton and multi-element lists. The
-- @This@/@That@/@These@ boundary contract is pinned by its own witness, on a
-- representation that exposes the final token.
module Axioma.Uncons
  ( unconsTopic,
  )
where

import Axioma.Run (runAxiomRow)
import Circuit.Axioma.Test (Axiom, assert)
import Circuit.Channel (Step (..), tape)
import Circuit.Uncons
import Control.Monad.Trans.State.Strict (runState, state)
import Data.These (These (..))
import Data.Traversable (mapAccumL)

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

-- * The tape witnesses: the loop, its normal form, and the boundary

-- | A step whose channel and output differ, so a lost channel or an
-- out-of-order output changes the comparison.
stepPair :: (Int, Int) -> (Int, Int)
stepPair (c, i) = (c + i, c * 10 + i)

stepF :: Int -> Int -> (Int, Int)
stepF = curry stepPair

-- | The uncons-driven tape: observe the container through 'uncons' and run the
-- step once per observed token, keeping the outputs in order. There is no
-- 'Traversable' constraint — the container only has to be observable, and the
-- outputs are collected as a list rather than rebuilt in the input's shape.
tapeU :: (Uncons f i) => (ch -> i -> (ch, o)) -> ch -> f -> (ch, [o])
tapeU f ch0 s0 = go ch0 s0 []
  where
    go ch s acc = case uncons s of
      That _ -> (ch, reverse acc)
      This i -> emit ch i acc
      These i rest ->
        let (ch', o) = f ch i
         in go ch' rest (o : acc)
    emit ch i acc =
      let (ch', o) = f ch i
       in (ch', reverse (o : acc))

-- | The three list presentations of one loop: 'tape' (which is 'mapAccumL' on a
-- traversable tape), 'mapAccumL' itself, and 'traverse' in 'State'.
tapeOf :: [Int] -> (Int, [Int])
tapeOf xs = case tape (Step stepPair) of Step g -> g (0, xs)

accumulated :: [Int] -> (Int, [Int])
accumulated xs = mapAccumL stepF 0 xs

inState :: [Int] -> (Int, [Int])
inState xs = swap (runState (traverse stepAction xs) 0)
  where
    -- 'state' takes the output first and the fresh channel second, and
    -- 'runState' returns them in the same order — the one place this traversal's
    -- pair order differs from 'mapAccumL'.
    stepAction i = state (\c -> let (c', o) = stepF c i in (o, c'))
    swap (os, c) = (c, os)

-- | Empty, singleton and two multi-element tapes: the uncons recursion, the
-- 'mapAccumL' loop and the 'State' traversal agree on the final channel and on
-- every output, and the concrete numbers pin state threading and output order.
tapeAgreesOk :: Bool
tapeAgreesOk =
  all
    (\xs -> tapeOf xs == accumulated xs && tapeOf xs == inState xs && tapeOf xs == tapeU stepF 0 xs)
    [[], [7], [1, 2, 3], [4, 5, 6, 7]]
    && tapeOf [] == (0, [])
    && tapeOf [7] == (7, [7])
    && tapeOf [1, 2, 3] == (6, [1, 12, 33])
    && tapeOf [4, 5, 6, 7] == (22, [4, 45, 96, 157])

-- | A tape that exposes its final observation, so both ends of the boundary are
-- reachable; a list never reports @This@, leaving exhaustion to the next
-- observation.
newtype Taped a = Taped [a]
  deriving (Eq, Show)

instance Uncons (Taped a) a where
  uncons (Taped []) = That (Taped [])
  uncons (Taped [x]) = This x
  uncons (Taped (x : xs)) = These x (Taped xs)

-- | The boundary contract as the loop reads it: @That@ stops with no token,
-- @This@ emits the final token and stops, @These@ emits the token and
-- continues. Each wrong reading changes a case — dropping @This@'s token loses
-- the singleton's only output, and reading @This@ as a continuation re-runs the
-- step on a representation that has no tail.
boundaryOk :: Bool
boundaryOk =
  (observed empty == That empty)
    && (observed single == This 7)
    && (observed pair == These 7 (Taped [8]))
    && tapeU stepF 0 empty == (0, [])
    && tapeU stepF 0 single == (7, [7])
    && tapeU stepF 0 pair == (15, [7, 78])
    && tapeU stepF 0 pair == tapeU stepF 0 [7, 8 :: Int]
  where
    empty = Taped ([] :: [Int])
    single = Taped [7 :: Int]
    pair = Taped [7, 8 :: Int]
    observed = uncons :: Taped Int -> These Int (Taped Int)

unconsAxioms :: [Axiom]
unconsAxioms =
  [ assert "list uncons reports exhaustion as That [] and a singleton as These x []" listUnconsOk,
    assert "stream uncons never ends: four observations are These and follow the step" streamUnconsOk,
    assert "Cons prepends from a right fold and consNil is its identity" consOk,
    assert "Snoc appends from a left fold and snocNil is its identity" snocOk,
    assert "Cons and Snoc construct the same list and Uncons observes it back" consSnocRoundTripOk,
    assert "tapeU (uncons recursion) equals tape and mapAccumL on empty, singleton and multi-element lists, and all three are traverse in State" tapeAgreesOk,
    assert "uncons boundary: That stops, This emits the final token and stops, These emits then continues" boundaryOk
  ]

unconsTopic :: IO [Bool]
unconsTopic = do
  putStrLn "Uncons oracles: observation boundaries, streams, and construction"
  mapM runAxiomRow unconsAxioms
