-- | Uniform oracles: the runtime interface value ('Eval') and its functor.
--
-- 'Pos', 'Dir', and 'Dirichlet' are type-level definitions over the phantom
-- 'Uniform' tag; they are checked by typechecking their exported aliases, not
-- by tautological identity assertions. The executable obligations here are
-- 'At' construction/matching and the 'Functor' laws on 'Eval'.
module Axioma.Uniform
  ( uniformTopic,
  )
where

import Circuit.Axioma.Test (Axiom (..), Verbosity (..), checkAxiom)
import Circuit.Uniform (Eval (At), Uniform)
import Control.Monad (when)
import Prelude

-- * Eval is the interface value at a context

evalFunctor :: Int -> Bool
evalFunctor n =
  case fmap (* 2) (At (even n) (\d -> d + n) :: Eval (Uniform Int Bool) Int) of
    At p k -> p == even n && k 3 == (3 + n) * 2

{- HLINT ignore "Functor law" -}
evalFunctorComposition :: Int -> Bool
evalFunctorComposition n =
  let base = At (even n) (\d -> d + n) :: Eval (Uniform Int Bool) Int
   in case (fmap (* 2) (fmap (+ 1) base), fmap ((* 2) . (+ 1)) base) of
        (At p1 k1, At p2 k2) ->
          p1 == even n
            && p2 == even n
            && k1 3 == (3 + n + 1) * 2
            && k2 3 == (3 + n + 1) * 2

interfaceAxioms :: [Axiom]
interfaceAxioms =
  [ Axiom "Eval functor" "fmap acts on the direction map and preserves the position" evalFunctor [-2, 0, 4],
    Axiom "Eval functor composition" "fmap f . fmap g == fmap (f . g) and the position is preserved" evalFunctorComposition [-2, 0, 4]
  ]

uniformTopic :: Verbosity -> IO [Bool]
uniformTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Uniform oracles: Eval functor behaviour (Pos/Dir/Dirichlet are type-level definitions)"
  mapM (checkAxiom verbosity) interfaceAxioms
