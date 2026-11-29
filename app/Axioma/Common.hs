-- | Shared helpers for the circuits axioma topic modules.
--
-- Assertion utilities used by more than one topic. Topic-specific
-- helpers live in their own module.
module Axioma.Common
  ( -- * Verbosity
    Verbosity (..),
    checkAxiom,
  )
where

import Circuit.Axioma.Test (Axiom, runAxiomWith, silent, stdout)

-- | Output granularity for the axioma runner.
data Verbosity
  = -- | One symbol for the whole run.
    Package
  | -- | One symbol per topic.
    Topic
  | -- | One symbol per axiom (the default).
    Axioms
  deriving (Show, Eq)

-- | Evaluate an axiom, printing its equation only when verbosity is 'Axioms'.
checkAxiom :: Verbosity -> Axiom -> IO Bool
checkAxiom verbosity = runAxiomWith (if verbosity == Axioms then stdout else silent)
