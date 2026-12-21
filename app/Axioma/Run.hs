-- | Local dispatcher and row rendering for the circuits Axioma executable.
module Axioma.Run
  ( Topic,
    runAxiomRow,
    runAxioma,
  )
where

import Circuit.Axioma.Test (Axiom (..), runAxiom)
import Control.Monad (unless)
import Data.List (isPrefixOf)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)

-- | A CLI-selectable topic: name, description, and its check action.
type Topic = (String, String, IO [Bool])

usageText :: String -> [Topic] -> String
usageText package topics =
  unlines $
    [ package <> "-axioma — topic-selectable axiom oracles",
      "",
      "Usage: " <> package <> "-axioma COMMAND",
      "",
      "  Run " <> package <> " oracles by topic",
      "",
      "Available options:",
      "  -h,--help                Show this help text",
      "",
      "Topics:"
    ]
      <> ["  " <> name <> "  " <> description | (name, description, _) <- topics]
      <> ["  all  run all topics"]

renderAxiom :: Bool -> Axiom -> String
renderAxiom ok a =
  (if ok then "PASS " else "FAIL ") <> case axiomClaim a of
    "" -> axiomName a
    claim -> axiomName a <> ": " <> claim

-- | Run one axiom, print its verdict row, and return the verdict.
runAxiomRow :: Axiom -> IO Bool
runAxiomRow a = do
  ok <- runAxiom a
  putStrLn (renderAxiom ok a)
  pure ok

runTopic :: [Topic] -> String -> IO [Bool]
runTopic topics name =
  case [run | (name', _, run) <- topics, name == name'] of
    run : _ -> run
    [] -> error ("unknown topic: " <> name)

runAll :: [Topic] -> String -> IO ()
runAll topics topic = do
  results <- case topic of
    "all" -> concat <$> mapM (\(name, _, run) -> putStrLn ("=== " <> name <> " ===") *> run) topics
    name -> runTopic topics name
  if and results
    then putStrLn "\nAll tests passed."
    else putStrLn "Some tests failed."
  unless (and results) exitFailure

-- | Run a package's topic-selectable axioma command-line interface.
runAxioma :: String -> [Topic] -> IO ()
runAxioma package topics = do
  args <- getArgs
  case parseCli package topics args of
    Left message -> do
      hPutStrLn stderr message
      exitFailure
    Right Nothing -> putStr (usageText package topics)
    Right (Just topic) -> runAll topics topic

parseCli :: String -> [Topic] -> [String] -> Either String (Maybe String)
parseCli package topics = go Nothing
  where
    names = map (\(name, _, _) -> name) topics
    go chosen [] = case chosen of
      Just name -> Right (Just name)
      Nothing -> Left ("missing command\n\n" <> usageText package topics)
    go chosen (arg : rest)
      | arg `elem` ["-h", "--help"] = Right Nothing
      | arg == "all" || arg `elem` names = case chosen of
          Nothing -> go (Just arg) rest
          Just _ -> Left ("unexpected argument: " <> arg)
      | "-" `isPrefixOf` arg = Left ("unknown option: " <> arg)
      | otherwise = Left ("unknown command: " <> arg)
