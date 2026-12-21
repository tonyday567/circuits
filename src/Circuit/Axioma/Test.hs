-- | A small oracle kit for the @circuits-axioma@ executable and downstream
-- oracle executables.
--
-- An 'Axiom' is a named claim with an effectful check. Use 'axiom' for an
-- extensional equation over finite witness inputs, and 'assert' or 'assertIO'
-- for a Boolean claim or effectful check with no inputs. 'runAxiom' runs one
-- check and returns its verdict; rendering and command-line dispatch live in
-- the executables.
module Circuit.Axioma.Test
  ( Axiom (..),
    axiom,
    assert,
    assertIO,
    runAxiom,
    printCircle,
  )
where

-- | A named claim and the check that decides it.
data Axiom = Axiom
  { axiomName :: String,
    axiomClaim :: String,
    axiomCheck :: IO Bool
  }

-- | An extensional equation: @name@ and @claim@ identify the law, and
-- @predicate@ is checked at every witness input. An empty witness list fails
-- rather than passing vacuously; use 'assert' for a claim with no inputs.
axiom :: String -> String -> (a -> Bool) -> [a] -> Axiom
axiom name claim predicate inputs =
  Axiom name claim $
    case inputs of
      [] -> pure False
      _ -> pure (all predicate inputs)

-- | A pure Boolean assertion with no witness inputs.
assert :: String -> Bool -> Axiom
assert label ok = Axiom label "" (pure ok)

-- | An effectful assertion with no witness inputs.
assertIO :: String -> IO Bool -> Axiom
assertIO label action = Axiom label "" action

-- | Run one axiom check and return its verdict.
runAxiom :: Axiom -> IO Bool
runAxiom = axiomCheck

-- | Print a filled or empty circle for a package verdict.
printCircle :: Bool -> IO ()
printCircle ok = putStr (if ok then "🟢" else "🔴")
