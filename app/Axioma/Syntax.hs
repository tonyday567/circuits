-- | Syntax oracles: free-layer beta, eta, and run/bind coherence.
module Axioma.Syntax
  ( syntaxTopic,
  )
where

import Circuit.Axioma.Test (Axiom (..), Verbosity (..), assert, checkAxiom)
import Circuit.Category (K (..), id, (.))
import Circuit.Net (SMC)
import Circuit.Syntax
import Circuit.Tensor (SemiTensor (..), Symmetric (..))
import Circuit.Trace (FreeTrace)
import Circuit.Traced (Trace (..))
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

-- | The 'SMC' Layer instance folds via 'run' and 'bind unit' agrees by value
-- on a structural row.
smcLayerOk :: Bool
smcLayerOk =
  run (tensor (Lift (+ 1)) (Lift (* 2)) :: SMC (,) (->) (Int, Int) (Int, Int)) (3, 4) == (4, 8)
    && run ((bind unit (tensor (Lift (+ 1)) (Lift (+ 2)) :: SMC (,) (->) (Int, Int) (Int, Int))) :: SMC (,) (->) (Int, Int) (Int, Int)) (3, 4)
      == (4, 6)

-- | The 'FreeTrace' Layer instance folds via 'run', including a trace row.
freeTraceLayerOk :: Bool
freeTraceLayerOk =
  run (Lift (+ 1) :: FreeTrace (,) (->) Int Int) 5 == 6
    && run (trace (Lift (\(ns, ()) -> (0 : ns, take 3 ns))) :: FreeTrace (,) (->) () [Int]) () == [0, 0, 0]

syntaxAxioms :: [Axiom]
syntaxAxioms =
  [ Axiom "beta" "bind h . unit == h with a nontrivial K Identity embedding" beta [-2, 0, 3],
    Axiom "eta" "bind unit == id on nested Free composition" eta [-2, 0, 3],
    Axiom "run/bind reference" "run and bind agree with the direct composition reference" runReference [-2, 3],
    assert "SMC Layer instance runs and bind unit agrees by value on a structural row" smcLayerOk,
    assert "FreeTrace Layer instance runs Lift and trace rows" freeTraceLayerOk
  ]

syntaxTopic :: Verbosity -> IO [Bool]
syntaxTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Syntax oracles: free-layer beta, eta, and run/bind coherence"
  mapM (checkAxiom verbosity) syntaxAxioms
