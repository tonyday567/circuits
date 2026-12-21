{-# LANGUAGE DataKinds #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# OPTIONS_GHC -Wno-partial-fields #-}

-- | Shared oracle channels, command-line runners, and finite enumeration
-- helpers for the @circuits-axioma*@ executables and downstream oracle
-- executables.
--
-- Assertion evaluation and rendering are pure channels. Output is a separate
-- effectful channel, with runners preserving the verdict independently of its
-- rendering. Finite enumeration and floating-point comparison remain ordinary
-- helpers.
module Circuit.Axioma.Test
  ( -- * Assertions
    Verdict (..),
    Axiom (..),
    assert,
    assertIO,
    renderVerdict,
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
import Data.List (isPrefixOf)
import Data.Maybe (fromMaybe)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Prelude hiding (curry, id, uncurry, (.))

-- $setup
-- >>> import Circuit.Channel (Channel (..))
-- >>> import Circuit.Tensor (Const (..))
-- >>> import Control.Monad (replicateM)

-- | A named executable law or assertion. Extensional equations carry a
-- reusable input predicate and finite witness inputs; assertions preserve
-- checks that do not have that shape. Different equations in one list may use
-- different input types.
--
-- 'axiomName' and 'axiomClaim' are both rendered at 'Axioms' verbosity
-- (@PASS name: claim@). An equation with no witness inputs is rejected as a
-- failed check rather than passing vacuously; use 'assert' for a Boolean
-- claim with no inputs.
data Axiom
  = forall a. Axiom
      { axiomName :: String,
        axiomClaim :: String,
        axiomPredicate :: a -> Bool,
        axiomInputs :: [a]
      }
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
  Axiom label claim predicate inputs ->
    case inputs of
      [] -> runCheckWith sink (label <> ": " <> claim <> " (no witness inputs)") False
      _ -> runCheckWith sink (label <> ": " <> claim) (all predicate inputs)
  Assert label action -> runCheckIOWith sink label action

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

usageText :: String -> Topics -> String
usageText package topics =
  unlines $
    [ package <> "-axioma — topic-selectable axiom oracles",
      "",
      "Usage: " <> package <> "-axioma COMMAND [-v|--verbosity LEVEL]",
      "",
      "  Run " <> package <> " oracles by topic",
      "",
      "Available options:",
      "  -v,--verbosity LEVEL     package | topic | axioms (default: Axioms)",
      "  -h,--help                Show this help text",
      "",
      "Topics:"
    ]
      <> ["  " <> name <> "  " <> description | (name, description, _) <- topics]
      <> ["  all  run all topics"]

parseVerbosity :: String -> Either String Verbosity
parseVerbosity "package" = Right Package
parseVerbosity "topic" = Right Topic
parseVerbosity "axioms" = Right Axioms
parseVerbosity other = Left ("unknown verbosity: " <> other)

data Options = Options String Verbosity

data Cli
  = CliHelp String
  | CliRun Options
  | CliError String

stripVerbosity :: String -> Maybe String
stripVerbosity arg =
  let prefix = "--verbosity="
   in if prefix `isPrefixOf` arg then Just (drop (length prefix) arg) else Nothing

parseCli :: String -> Topics -> [String] -> Cli
parseCli package topics = go Nothing Axioms
  where
    names = map (\(name, _, _) -> name) topics
    go topic verbosity [] = case topic of
      Just name -> CliRun (Options name verbosity)
      Nothing -> CliError ("missing command\n\n" <> usageText package topics)
    go topic verbosity (arg : rest)
      | arg `elem` ["-h", "--help"] = CliHelp (usageText package topics)
      | arg `elem` ["-v", "--verbosity"] = case rest of
          [] -> CliError "option --verbosity requires an argument"
          level : more -> case parseVerbosity level of
            Left err -> CliError err
            Right v -> go topic v more
      | Just level <- stripVerbosity arg = case parseVerbosity level of
          Left err -> CliError err
          Right v -> go topic v rest
      | arg == "all" || arg `elem` names = case topic of
          Nothing -> go (Just arg) verbosity rest
          Just _ -> CliError ("unexpected argument: " <> arg)
      | "-" `isPrefixOf` arg = CliError ("unknown option: " <> arg)
      | otherwise = CliError ("unknown command: " <> arg)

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
  args <- getArgs
  case parseCli package topics args of
    CliHelp message -> putStr message
    CliError message -> do
      hPutStrLn stderr message
      exitFailure
    CliRun (Options topic verbosity) -> case verbosity of
      Axioms -> runAxioms topics topic
      Topic -> runTopicLevel topics topic
      Package -> runPackage topics topic

-- | Approximate equality for floating-point oracles.
approx :: Double -> Double -> Bool
approx x y = abs (x - y) < 1e-9

-- | Enumerate all functions from a finite domain to a finite codomain.
--
-- The domain list is the exhaustive finite enumeration of the domain, so the
-- result has cardinality @|codomain| ^ |domain|@ — including @n^0 = 1@ and
-- @0^0 = 1@. An empty domain returns a singleton function (an empty case over
-- the uninhabited argument, since no listed input exists) for every codomain,
-- including @[]@. A nonempty domain with an empty codomain returns @[]@.
--
-- >>> length (enumFunctions ([] :: [Int]) [True, False])
-- 1
-- >>> length (enumFunctions ([] :: [Int]) ([] :: [Int]))
-- 1
-- >>> length (enumFunctions [False, True] ([] :: [Int]))
-- 0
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
--
-- >>> map (\f -> (f False, f True)) (allBoolFns :: [Bool -> Bool])
-- [(False,False),(False,True),(True,False),(True,True)]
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
