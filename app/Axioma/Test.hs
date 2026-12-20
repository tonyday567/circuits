{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Executable-private oracle channels, command-line runners, and finite
-- enumeration helpers for the @circuits-axioma*@ executables.
--
-- Assertion evaluation and rendering are pure channels. Output is a separate
-- effectful channel, with runners preserving the verdict independently of its
-- rendering. Finite enumeration and floating-point comparison remain ordinary
-- helpers.
module Axioma.Test
  ( -- * Assertions
    Verdict (..),
    Axiom (..),
    assert,
    assertIO,
    renderVerdict,
    runAxiom,
    runAxiomWith,
    check,
    checkIO,
    stdout,
    silent,
    runCheck,
    runCheckIO,
    runCheckWith,
    runCheckIOWith,

    -- * Groups
    Group (..),
    group,
    summary,
    renderGroup,
    runGroup,
    runGroupWith,

    -- * Topics
    Verbosity (..),
    checkV,
    checkAxiom,
    Topics,
    runAxioma,

    -- * Comparisons
    approx,

    -- * Finite enumeration
    enumFunctions,
    enumCartesian,
    allBoolFns,
    pairBoolFns,
    pairDoubleFns,
  )
where

import Circuit.Category (K (..), (.))
import Circuit.Channel (Channel (..), Poles)
import Circuit.Tensor (Const (..))
import Control.Monad (replicateM, unless, void)
import Data.Maybe (fromMaybe)
import Options.Applicative hiding (Const, action)
import System.Exit (exitFailure)
import Prelude hiding (curry, id, uncurry, (.))

-- $setup
-- >>> import Circuit.Channel (Channel (..))
-- >>> import Circuit.Tensor (Const (..))
-- >>> import Control.Monad (replicateM)

-- | A named executable law or assertion. Extensional equations carry a
-- reusable input predicate and finite witness inputs; assertions preserve
-- checks that do not have that shape. Different equations in one list may use
-- different input types.
data Axiom
  = forall a. Axiom String String (a -> Bool) [a]
  | Assert String (IO Bool)

-- | A pure assertion that is not one extensional equation.
assert :: String -> Bool -> Axiom
assert label = Assert label . pure

-- | An effectful assertion that is not one extensional equation.
assertIO :: String -> IO Bool -> Axiom
assertIO = Assert

-- | The structured result of one named assertion.
data Verdict = Verdict
  { name :: String,
    passed :: Bool
  }
  deriving (Show, Eq)

-- | Render a verdict without performing output.
--
-- >>> let verdict = commit check (Const ("identity", True))
-- >>> let Const line = emit check verdict
-- >>> line
-- "PASS identity"
-- >>> passed verdict
-- True
renderVerdict :: Verdict -> String
renderVerdict (Verdict label ok) = (if ok then "PASS " else "FAIL ") <> label

-- | Evaluate and render one pure assertion. Commit produces the structured
-- verdict; emit renders it. Neither leg writes to stdout.
check :: Poles Verdict (->) (String, Bool) String
check =
  Channel
    (\(Const (label, ok)) -> Verdict label ok)
    (Const . renderVerdict)

-- | Evaluate and render one effectful assertion with the same channel
-- boundary as 'check'.
checkIO :: Poles Verdict (K IO) (String, IO Bool) String
checkIO =
  Channel
    (K $ \(Const (label, action)) -> Verdict label <$> action)
    (K $ pure . Const . renderVerdict)

output :: (String -> IO ()) -> Poles () (K IO) String ()
output write =
  Channel
    (K $ \(Const line) -> void (write line))
    (K $ \() -> pure (Const ()))

-- | Write rendered assertions to stdout.
stdout :: Poles () (K IO) String ()
stdout = output putStrLn

-- | Discard rendered assertions while preserving their verdicts.
silent :: Poles () (K IO) String ()
silent = output (const (pure ()))

-- | Run one pure assertion through an explicitly selected output channel.
-- Suppressed output preserves the verdict.
--
-- >>> runCheckWith silent "quiet failure" False
-- False
runCheckWith :: Poles () (K IO) String () -> String -> Bool -> IO Bool
runCheckWith sink label ok = do
  let verdict = commit check (Const (label, ok))
      Const line = emit check verdict
  runK (commit sink) (Const line)
  pure (passed verdict)

-- | Run one effectful assertion through an explicitly selected output channel.
--
-- >>> runCheckIOWith silent "effectful" (pure True)
-- True
runCheckIOWith :: Poles () (K IO) String () -> String -> IO Bool -> IO Bool
runCheckIOWith sink label action = do
  verdict <- runK (commit checkIO) (Const (label, action))
  Const line <- runK (emit checkIO) verdict
  runK (commit sink) (Const line)
  pure (passed verdict)

-- | Evaluate an equation at all its inputs, or run an assertion, through an
-- explicitly selected output channel.
--
-- >>> runAxiomWith silent (Axiom "involution" "not . not == id" (\a -> not (not a) == a) [False, True])
-- True
-- >>> runAxiomWith silent (assertIO "effectful" (pure True))
-- True
runAxiomWith :: Poles () (K IO) String () -> Axiom -> IO Bool
runAxiomWith sink axiom = case axiom of
  Axiom _ label predicate inputs ->
    runCheckWith sink label (all predicate inputs)
  Assert label action -> runCheckIOWith sink label action

-- | Print and evaluate an axiom at all its inputs.
runAxiom :: Axiom -> IO Bool
runAxiom = runAxiomWith stdout

-- | Print and return one pure assertion.
--
-- >>> runCheck "printed" True
-- PASS printed
-- True
runCheck :: String -> Bool -> IO Bool
runCheck = runCheckWith stdout

-- | Print and return one effectful assertion.
runCheckIO :: String -> IO Bool -> IO Bool
runCheckIO = runCheckIOWith stdout

-- | Named results collected under one topic or suite.
data Group = Group
  { groupName :: String,
    groupResults :: [Bool]
  }
  deriving (Show, Eq)

-- | Collect results under a name without deciding how to render them.
group :: String -> [Bool] -> Group
group = Group

-- | Whether every result in a group passed. Empty groups pass, matching 'and'.
--
-- >>> summary (group "core" [True, True])
-- True
-- >>> summary (group "broken" [True, False])
-- False
summary :: Group -> Bool
summary = and . groupResults

-- | Render a one-line group summary without performing output.
--
-- >>> renderGroup (group "core" [True, True]) == "core 🟢"
-- True
-- >>> renderGroup (group "broken" [True, False]) == "broken 🔴"
-- True
renderGroup :: Group -> String
renderGroup results = groupName results <> (if summary results then " 🟢" else " 🔴")

-- | Evaluate and print one named group, returning its collected results.
runGroup :: String -> IO [Bool] -> IO Group
runGroup = runGroupWith stdout

-- | Evaluate a named group through an explicitly selected output channel.
--
-- >>> summary <$> runGroupWith silent "quiet" (pure [True, False])
-- False
runGroupWith :: Poles () (K IO) String () -> String -> IO [Bool] -> IO Group
runGroupWith sink label action = do
  results <- group label <$> action
  runK (commit sink) (Const (renderGroup results))
  pure results

-- | Output granularity for an axioma runner.
data Verbosity
  = Package
  | Topic
  | Axioms
  deriving (Show, Eq)

verdictOutput :: Verbosity -> Poles () (K IO) String ()
verdictOutput verbosity = if verbosity == Axioms then stdout else silent

-- | Run a pure check at the selected verbosity.
checkV :: Verbosity -> String -> Bool -> IO Bool
checkV verbosity = runCheckWith (verdictOutput verbosity)

-- | Evaluate an axiom at the selected verbosity.
checkAxiom :: Verbosity -> Axiom -> IO Bool
checkAxiom verbosity = runAxiomWith (verdictOutput verbosity)

-- | Named topics and their runners, keyed by command-line name.
type Topics = [(String, String, Verbosity -> IO [Bool])]

topicParser :: Topics -> Parser String
topicParser topics =
  subparser $
    commandGroup "Topics:"
      <> foldMap
        (\(name, description, _) -> command name (info (pure name <**> helper) (progDesc description)))
        topics
      <> command "all" (info (pure "all" <**> helper) (progDesc "run all topics"))

verbosityParser :: Parser Verbosity
verbosityParser =
  option
    (eitherReader readVerbosity)
    ( long "verbosity"
        <> short 'v'
        <> metavar "LEVEL"
        <> value Axioms
        <> showDefault
        <> help "package | topic | axioms"
    )
  where
    readVerbosity "package" = Right Package
    readVerbosity "topic" = Right Topic
    readVerbosity "axioms" = Right Axioms
    readVerbosity other = Left ("unknown verbosity: " ++ other)

data Options = Options String Verbosity

optionsParser :: Topics -> Parser Options
optionsParser topics = Options <$> topicParser topics <*> verbosityParser

opts :: String -> Topics -> ParserInfo Options
opts package topics =
  info
    (optionsParser topics <**> helper)
    ( fullDesc
        <> progDesc ("Run " <> package <> " oracles by topic")
        <> header (package <> "-axioma — topic-selectable axiom oracles")
    )

runTopic :: Topics -> String -> Verbosity -> IO [Bool]
runTopic topics name =
  case [run | (name', _, run) <- topics, name == name'] of
    run : _ -> run
    [] -> error ("unknown topic: " <> name)

printCircle :: Bool -> IO ()
printCircle ok = putStr (if ok then "🟢" else "🔴")

runAxioms :: Topics -> String -> IO ()
runAxioms topics topic = do
  results <- case topic of
    "all" -> concat <$> mapM (\(name, _, run) -> putStrLn ("=== " <> name <> " ===") *> run Axioms) topics
    name -> runTopic topics name Axioms
  if and results
    then putStrLn "\nAll tests passed."
    else putStrLn "Some tests failed."
  unless (and results) exitFailure

runTopicLevel :: Topics -> String -> IO ()
runTopicLevel topics topic = do
  ok <- case topic of
    "all" -> all summary <$> mapM (\(name, _, run) -> runGroup name (run Topic)) topics
    name -> summary <$> runGroup name (runTopic topics name Topic)
  putStrLn (if ok then "All tests passed." else "Some tests failed.")
  unless ok exitFailure

runPackage :: Topics -> String -> IO ()
runPackage topics topic = do
  results <- case topic of
    "all" -> concat <$> mapM (\(_, _, run) -> run Package) topics
    name -> runTopic topics name Package
  let ok = and results
  printCircle ok
  putStrLn ""
  unless ok exitFailure

-- | Run a package's string-keyed axioma command-line interface.
runAxioma :: String -> Topics -> IO ()
runAxioma package topics = do
  Options topic verbosity <- execParser (opts package topics)
  case verbosity of
    Axioms -> runAxioms topics topic
    Topic -> runTopicLevel topics topic
    Package -> runPackage topics topic

-- | Approximate equality for floating-point oracles.
approx :: Double -> Double -> Bool
approx x y = abs (x - y) < 1e-9

-- | Enumerate all functions from a finite domain to a finite codomain.
--
-- An empty domain or codomain enumerates to no functions (the empty-domain
-- case is not supported by this representation).
enumFunctions :: (Eq a) => [a] -> [b] -> [a -> b]
enumFunctions [] _ = []
enumFunctions _ [] = []
enumFunctions domain codomain@(defaultVal : _) =
  map
    (\vals x -> fromMaybe defaultVal (lookup x (zip domain vals)))
    (replicateM (length domain) codomain)

-- | Cartesian product of two lists.
enumCartesian :: [a] -> [b] -> [(a, b)]
enumCartesian xs ys = [(x, y) | x <- xs, y <- ys]

-- | All functions from a finite bounded enumerable type to 'Bool'.
allBoolFns :: forall a. (Bounded a, Enum a) => [a -> Bool]
allBoolFns = map (\bits a -> bits !! fromEnum a) (replicateM (fromEnum (maxBound :: a) + 1) [False, True])

-- | All functions on pairs drawn from the supplied finite enumeration.
--
-- The truth tables are indexed by the supplied values, so singleton and
-- non-contiguous enumerations remain total.
--
-- >>> map (\f -> f (True, True)) (pairBoolFns [True])
-- [False,True]
-- >>> map (\f -> map f (enumCartesian "ac" "ac")) (pairBoolFns "ac") == replicateM 4 [False, True]
-- True
pairBoolFns :: forall b. (Eq b) => [b] -> [(b, b) -> Bool]
pairBoolFns bs = enumFunctions (enumCartesian bs bs) [False, True]

-- | Boolean-valued pair functions rendered as {0,1}-valued 'Double' functions.
--
-- >>> and [d p == (if b p then 1 else 0) | (b, d) <- zip (pairBoolFns "ac") (pairDoubleFns "ac"), p <- enumCartesian "ac" "ac"]
-- True
pairDoubleFns :: (Eq b) => [b] -> [(b, b) -> Double]
pairDoubleFns bs = map (\k p -> if k p then 1 else 0) (pairBoolFns bs)
