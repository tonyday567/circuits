module Main (main) where

import Axioma.BiK (biKTopic)
import Axioma.BimonoidNet (bimonoidNetTopic)
import Axioma.Category (categoryTopic)
import Axioma.Common (Verbosity (..))
import Axioma.Effect (effectTopic)
import Axioma.Hyper (hyperTopic)
import Axioma.Linear (linearTopic)
import Axioma.Machine (machineTopic)
import Axioma.Poles (polesTopic)
import Axioma.Poly (polyTopic)
import Axioma.Post (postTopic)
import Axioma.Pullback (pullbackTopic)
import Axioma.SemiTensor (semiTensorTopic)
import Axioma.Shared (sharedTopic)
import Axioma.Span (spanTopic)
import Axioma.Syntax (syntaxTopic)
import Axioma.These (theseTopic)
import Axioma.Traced (tracedTopic)
import Circuit.Axioma.Test (runGroup, summary)
import Options.Applicative
import Prelude hiding (id, (.))

topics :: [(String, String, Verbosity -> IO [Bool])]
topics =
  [ ("bik", "BiK oracles: biaction category laws, the strength spend, and the Either bridge", biKTopic),
    ("bimonoidnet", "Bimonoid net oracles: fan-in shape cannot change a bimonoid net's result", bimonoidNetTopic),
    ("category", "Category, comonad, and FunctionLike oracles", categoryTopic),
    ("effect", "Effectful K IO and FreeTrace (,) (K IO) oracles", effectTopic),
    ("hyper", "Hyper oracles: initial-syntax to final-encoding triangles", hyperTopic),
    ("linear", "Linear oracles: Par, distributors, internal hom, and exponentials", linearTopic),
    ("machine", "Machine oracles", machineTopic),
    ("poles", "Poles oracles: memoryless channels and bodyAsStep", polesTopic),
    ("poly", "Poly oracles: Morphism category, composition product, cells, and prisms", polyTopic),
    ("post", "Postal oracles: ancestry, delivery, logs, inboxes, and receipts", postTopic),
    ("pullback", "Pullback oracles: chain rule under feedback for cotangent nets", pullbackTopic),
    ("shared", "Shared-medium scheduling, centrality, and Channel These oracles", sharedTopic),
    ("semitensor", "SemiTensor oracles: Const, the forgetful semigroupoidal tensor", semiTensorTopic),
    ("span", "Finite-span equipment oracles", spanTopic),
    ("syntax", "Syntax oracles: free-layer beta, eta, and run/bind coherence", syntaxTopic),
    ("these", "These oracles: hand-written instances vs the derived (,) + Either reference", theseTopic),
    ("traced", "Traced oracles: base structural laws and their composite spends", tracedTopic)
  ]

topicParser :: Parser String
topicParser =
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

optionsParser :: Parser Options
optionsParser = Options <$> topicParser <*> verbosityParser

opts :: ParserInfo Options
opts =
  info
    (optionsParser <**> helper)
    ( fullDesc
        <> progDesc "Run circuits oracles by topic"
        <> header "circuits-axioma — topic-selectable axiom oracles"
    )

runTopic :: String -> Verbosity -> IO [Bool]
runTopic name =
  case [run | (name', _, run) <- topics, name == name'] of
    run : _ -> run
    [] -> error ("unknown topic: " <> name)

greenCircle :: String
greenCircle = "🟢"

redCircle :: String
redCircle = "🔴"

printCircle :: Bool -> IO ()
printCircle ok = putStr (if ok then greenCircle else redCircle)

runAxioms :: String -> IO ()
runAxioms topic = do
  results <- case topic of
    "all" -> concat <$> mapM (\(name, _, run) -> putStrLn ("=== " <> name <> " ===") *> run Axioms) topics
    name -> runTopic name Axioms
  if and results
    then putStrLn "\nAll tests passed."
    else error "Some tests failed."

runTopicLevel :: String -> IO ()
runTopicLevel topic = do
  ok <- case topic of
    "all" -> all summary <$> mapM (\(name, _, run) -> runGroup name (run Topic)) topics
    name -> summary <$> runGroup name (runTopic name Topic)
  putStrLn (if ok then "All tests passed." else "Some tests failed.")

runPackage :: String -> IO ()
runPackage topic = do
  results <- case topic of
    "all" -> concat <$> mapM (\(_, _, run) -> run Package) topics
    name -> runTopic name Package
  printCircle (and results)
  putStrLn ""

main :: IO ()
main = do
  Options topic verbosity <- execParser opts
  case verbosity of
    Axioms -> runAxioms topic
    Topic -> runTopicLevel topic
    Package -> runPackage topic
