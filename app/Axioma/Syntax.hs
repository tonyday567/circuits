-- | Syntax oracles: free-layer beta, eta, and run/bind coherence.
module Axioma.Syntax
  ( syntaxTopic,
  )
where

import Circuit.Axioma.Test (Axiom (..), Verbosity (..), checkAxiom)
import Circuit.Category (K (..), id, (.))
import Circuit.Syntax
import Control.Monad (when)
import Data.Functor.Identity (Identity (..))
import Prelude hiding (id, (.))

embed :: (a -> b) -> K Identity a b
embed f = K (Identity . f)

nested :: Free (->) Int Int
nested = FreeCompose (FreeCompose (FreeLift (+ 1)) (FreeLift (* 2))) (FreeLift (\a -> a - 3))

beta :: Int -> Bool
beta a = runK folded a == runK (embed (* 2)) a
  where
    generator = unit (* 2) :: Free (->) Int Int
    folded = bind embed generator :: K Identity Int Int

eta :: Int -> Bool
eta a = run folded a == run nested a
  where
    folded = bind unit nested :: Free (->) Int Int

referenceFold :: Int -> Int
referenceFold a = (a - 3) * 2 + 1

runReference :: Int -> Bool
runReference a =
  run nested a == referenceFold a
    && runK (bind embed nested) a == Identity (referenceFold a)

syntaxAxioms :: [Axiom]
syntaxAxioms =
  [ Axiom "beta" "bind h . unit == h with a nontrivial K Identity embedding" beta [-2, 0, 3],
    Axiom "eta" "bind unit == id on nested Free composition" eta [-2, 0, 3],
    Axiom "run/bind reference" "run and bind agree with the direct composition reference" runReference [-2, 3]
  ]

syntaxTopic :: Verbosity -> IO [Bool]
syntaxTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Syntax oracles: free-layer beta, eta, and run/bind coherence"
  mapM (checkAxiom verbosity) syntaxAxioms
