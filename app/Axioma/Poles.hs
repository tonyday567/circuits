-- | Poles oracles: the memoryless Channel corner and sequential fusion.
module Axioma.Poles
  ( polesTopic,
  )
where

import Axioma.Common (Verbosity (..), checkAxiom)
import Circuit.Axioma.Test (Axiom, assert, assertIO)
import Circuit.Category (K (..), runK)
import Circuit.Channel (Channel (..), Poles, Step (..), bodyAsStep)
import Circuit.Tensor (Const (..))
import Control.Monad (void, when)
import Data.IORef (modifyIORef', newIORef, readIORef)

polesAxioms :: [Axiom]
polesAxioms =
  [ assert "bodyAsStep writes and then reads at the Const corner" $
      let p :: Poles () (->) Int Int
          p = Channel (const ()) (const (Const 42))
       in case bodyAsStep p of
            Step f -> f (Const 7) == Const 42,
    assertIO "bodyAsStep runs the write effect before the read" $ do
      ref <- newIORef (0 :: Int)
      let p :: Poles () (K IO) Int Int
          p =
            Channel
              (K (\(Const x) -> void (modifyIORef' ref (+ x))))
              (K (\() -> pure (Const 42)))
      r <- case bodyAsStep p of
        Step f -> runK f (Const 5)
      residual <- readIORef ref
      pure (r == Const 42 && residual == 5)
  ]

polesTopic :: Verbosity -> IO [Bool]
polesTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Poles oracles"
  mapM (checkAxiom verbosity) polesAxioms
