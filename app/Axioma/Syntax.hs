-- | Syntax oracles: free-layer beta, eta, and run/bind coherence.
module Axioma.Syntax
  ( syntaxTopic,
  )
where

import Circuit.Axioma.Test (Axiom (..), Verbosity (..), assert, assertIO, checkAxiom, runAxiomWith, silent)
import Circuit.Bimonoid (Dagger (..), dagger)
import Circuit.Category (K (..), id, runK, (.))
import Circuit.Net (Net, SMC, daggerSMC, widen)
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
    && run (bind unit (tensor (Lift (+ 1)) (Lift (+ 2)) :: SMC (,) (->) (Int, Int) (Int, Int)) :: SMC (,) (->) (Int, Int) (Int, Int)) (3, 4)
      == (4, 6)

-- | The 'FreeTrace' Layer instance folds via 'run', including a trace row.
freeTraceLayerOk :: Bool
freeTraceLayerOk =
  run (Lift (+ 1) :: FreeTrace (,) (->) Int Int) 5 == 6
    && run (trace (Lift (\(ns, ()) -> (0 : ns, take 3 ns))) :: FreeTrace (,) (->) () [Int]) () == [0, 0, 0]

-- | An Axiom with no witness inputs must fail loudly rather than pass
-- vacuously. The oracle runs the guard through the silent channel.
emptyWitnessFails :: IO Bool
emptyWitnessFails = do
  empty <- runAxiomWith silent (Axiom "empty-witness" "all over [] is not a check" (const True) ([] :: [Int]))
  nonEmpty <- runAxiomWith silent (Axiom "nonempty-witness" "all over one input" (\n -> n == (1 :: Int)) [1])
  pure (not empty && nonEmpty)

-- | The kept daggerSMC mirror reverses composition and daggers each Lift;
-- @widen . daggerSMC@ mirrors an SMC term inside Net and agrees with
-- 'dagger' over the evaluated 'Dagger' arrow.
daggerSMCOk :: Bool
daggerSMCOk =
  let d =
        Lift (Dagger (+ 1) (subtract 1))
          . Lift (Dagger (* 2) (`div` 2)) ::
          SMC (,) (Dagger (->)) Int Int
      mirrored = eval (daggerSMC d)
      widened = run (widen (daggerSMC d) :: Net (,) (Dagger (->)) Int Int)
   in front mirrored 10 == 4
        && back mirrored 5 == 11
        && front widened 10 == 4
        && front (dagger (eval d)) 10 == 4

-- | evalInto folds free syntax into a different target category (K Identity),
-- mapping base arrows through the embedding rather than identity.
evalIntoEmbeddingOk :: Bool
evalIntoEmbeddingOk =
  runIdentity (runK (evalInto toK expr) 5) == 12
    && runIdentity (runK (evalInto toK (Lift (+ 1) :: Syntax SigCompose (->) Int Int)) 2) == 3
  where
    toK :: (a -> b) -> K Identity a b
    toK f = K (pure . f)
    expr :: Syntax SigCompose (->) Int Int
    expr = Oper (SigCompose (Lift (* 2)) (Lift (+ 1)))

syntaxAxioms :: [Axiom]
syntaxAxioms =
  [ Axiom "beta" "bind h . unit == h with a nontrivial K Identity embedding" beta [-2, 0, 3],
    Axiom "eta" "bind unit == id on nested Free composition" eta [-2, 0, 3],
    Axiom "run/bind reference" "run and bind agree with the direct composition reference" runReference [-2, 3],
    assert "evalInto folds into K Identity through a non-identity embedding" evalIntoEmbeddingOk,
    assert "SMC Layer instance runs and bind unit agrees by value on a structural row" smcLayerOk,
    assert "FreeTrace Layer instance runs Lift and trace rows" freeTraceLayerOk,
    assertIO "empty witness list fails loudly instead of passing vacuously" emptyWitnessFails,
    assert "daggerSMC mirrors a lifted Dagger arrow by swapping directions" daggerSMCOk
  ]

syntaxTopic :: Verbosity -> IO [Bool]
syntaxTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Syntax oracles: free-layer beta, eta, and run/bind coherence"
  mapM (checkAxiom verbosity) syntaxAxioms
