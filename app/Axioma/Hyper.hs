module Axioma.Hyper
  ( hyperTopic,
  )
where

import Circuit.Axioma.Test (Axiom (..), Verbosity (..), assert, checkAxiom)
import Circuit.Category (K (..), (.))
import Circuit.Hyper
import Circuit.Syntax (SigCompose (..), Syntax (..), eval, (:+:) (..))
import Circuit.Trace (FreeTrace, SigTrace (..))
import Control.Monad (when)
import Data.Functor.Identity (Identity (..))
import Prelude hiding (id, (.))

composed :: FreeTrace (,) (->) Int Int
composed = Oper (L (SigCompose (Lift (+ 1)) (Lift (* 2))))

encodeComposition :: Int -> Bool
encodeComposition a = observe (encode composed) a == eval composed a

looped :: FreeTrace (,) (->) () [Int]
looped = Oper (R (SigTrace (Lift body)))
  where
    body ~(ns, ()) = (0 : ns, take 3 ns)

encodeTrace :: () -> Bool
encodeTrace () = observe (encode looped) () == eval looped () && eval looped () == [0, 0, 0]

composedK :: FreeTrace (,) (K Identity) Int Int
composedK =
  Oper
    ( L
        ( SigCompose
            (Lift (K (Identity . (+ 1))))
            (Lift (K (Identity . (* 2))))
        )
    )

encodeKLift :: Int -> Bool
encodeKLift a =
  runIdentity (observeK (encodeK lifted) a) == runIdentity (runK (eval lifted) a)
  where
    lifted = Lift (K (Identity . (* 3))) :: FreeTrace (,) (K Identity) Int Int

encodeKComposition :: Int -> Bool
encodeKComposition a =
  runIdentity (observeK (encodeK composedK) a) == runIdentity (runK (eval composedK) a)

loopedK :: FreeTrace (,) (K Identity) () [Int]
loopedK = Oper (R (SigTrace (Lift body)))
  where
    body = K (\ ~(ns, ()) -> Identity (0 : ns, take 3 ns))

encodeKTrace :: () -> Bool
encodeKTrace () =
  runIdentity (observeK (encodeK loopedK) ())
    == runIdentity (runK (eval loopedK) ())
    && runIdentity (runK (eval loopedK) ()) == [0, 0, 0]

-- | Function-category helpers: lift/observe/push/baseHyper/runHyper and the
-- bidirectional pattern must agree on values, constants, and loop closure.
hyperHelpersOk :: Bool
hyperHelpersOk =
  observe (lift (* 2) :: Hyper Int Int) 5 == 10
    && observe (push (+ 1) (lift (* 2) :: Hyper Int Int)) 5 == 6
    && observe (baseHyper 42 :: Hyper Int Int) (error "baseHyper forced its input") == 42
    && runHyper (Hyper (\_ -> 42 :: Int)) == 42

-- | Kleisli helpers mirror the function-category boundary under Identity.
hyperKHelpersOk :: Bool
hyperKHelpersOk =
  let times2 = K (Identity . (* 2)) :: K Identity Int Int
      plus1 = K (Identity . (+ 1)) :: K Identity Int Int
      constant = baseK (42 :: Int) :: HyperA (K Identity) Int Int
   in runIdentity (observeK (liftK times2) 5) == 10
        && runIdentity (observeK (pushK plus1 (liftK times2)) 5) == 6
        && runIdentity (runHyperK constant) == 42

hyperAxioms :: [Axiom]
hyperAxioms =
  [ Axiom "encode composition triangle" "observe . encode == eval at SigCompose" encodeComposition [-2, 0, 3],
    Axiom "encode trace triangle" "observe . encode == eval at SigTrace, with a productive lazy loop" encodeTrace [()],
    Axiom "encodeK lift triangle" "observeK . encodeK == eval at Lift" encodeKLift [-2, 0, 3],
    Axiom "encodeK composition triangle" "observeK . encodeK == eval at SigCompose" encodeKComposition [-2, 0, 3],
    Axiom "encodeK trace triangle" "observeK . encodeK == eval at SigTrace through mfix" encodeKTrace [()],
    assert "function hyperfunction helpers: lift/observe/push/baseHyper/runHyper and pattern Hyper" hyperHelpersOk,
    assert "Kleisli hyperfunction helpers: liftK/observeK/pushK/baseK/runHyperK" hyperKHelpersOk
  ]

hyperTopic :: Verbosity -> IO [Bool]
hyperTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Hyper oracles: initial-syntax to final-encoding triangles"
  mapM (checkAxiom verbosity) hyperAxioms
