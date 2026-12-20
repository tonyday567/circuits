{-# LANGUAGE TypeFamilies #-}

-- | Uniform interface oracles: Pos/Dir projection, Dirichlet pairing, and Eval.
module Axioma.Uniform
  ( uniformTopic,
  )
where

import Circuit.Axioma.Test (Axiom (..), Verbosity (..), checkAxiom)
import Circuit.Uniform (Dir, Dirichlet, Eval (At), Pos, Uniform)
import Control.Monad (when)
import Prelude

-- * Pos and Dir are the parameters of Uniform

dirWitness :: Dir (Uniform Int String) -> Int
dirWitness = id

posWitness :: Pos (Uniform Int String) -> String
posWitness = id

posDirReduction :: (Int, String) -> Bool
posDirReduction (d, p) = dirWitness d == d && posWitness p == p

-- * Dirichlet (Day-×) pairs positions and pairs directions

dirichletSameType ::
  Eval (Dirichlet (Uniform Int Bool) (Uniform Char String)) String ->
  Eval (Uniform (Int, Char) (Bool, String)) String
dirichletSameType = id

dirichletPairs :: ((Bool, String), (Int, Char)) -> Bool
dirichletPairs (pos, dir) =
  case (At pos (\(n, c) -> show n ++ [c]) :: Eval (Dirichlet (Uniform Int Bool) (Uniform Char String)) String) of
    At p k -> case dirichletSameType (At p k) of
      At p' k' -> p' == pos && k dir == show (fst dir) ++ [snd dir] && k' dir == k dir

-- * Eval is the interface value at a context

evalFunctor :: Int -> Bool
evalFunctor n =
  case fmap (* 2) (At (even n) (\d -> d + n) :: Eval (Uniform Int Bool) Int) of
    At p k -> p == even n && k 3 == (3 + n) * 2

-- * Named interface aliases reduce through Pos/Dir

type SMCPoly = Uniform () (Int, Double)

smcDir :: () -> Dir SMCPoly
smcDir = id

smcPos :: (Int, Double) -> Pos SMCPoly
smcPos = id

aliasProjections :: ((), (Int, Double)) -> Bool
aliasProjections (d, p) = smcDir d == () && smcPos p == p

interfaceAxioms :: [Axiom]
interfaceAxioms =
  [ Axiom "Pos/Dir reduction" "Dir and Pos are the parameters of Uniform" posDirReduction [(i, s) | i <- [-2, 0, 5], s <- ["x", "pos"]],
    Axiom "Dirichlet pairing" "Dirichlet pairs positions and pairs directions, definitionally the Uniform pair" dirichletPairs [((False, "a"), (1, 'x')), ((True, "o"), (-3, 'q'))],
    Axiom "Eval functor" "fmap acts on the direction map and preserves the position" evalFunctor [-2, 0, 4],
    Axiom "interface alias projections" "Dir/Pos reduce through a named Uniform alias" aliasProjections [((), (3, 1.5)), ((), (-2, 0.0))]
  ]

uniformTopic :: Verbosity -> IO [Bool]
uniformTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Uniform oracles: Pos/Dir, Dirichlet pairing, and Eval"
  mapM (checkAxiom verbosity) interfaceAxioms
