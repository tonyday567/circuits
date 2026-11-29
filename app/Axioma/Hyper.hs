module Axioma.Hyper
  ( hyperTopic,
  )
where

import Axioma.Common (Verbosity (..), checkAxiom)
import Circuit.Axioma.Test (Axiom (..))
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

hyperAxioms :: [Axiom]
hyperAxioms =
  [ Axiom "encode composition triangle" "observe . encode == eval at SigCompose" encodeComposition [-2, 0, 3],
    Axiom "encode trace triangle" "observe . encode == eval at SigTrace, with a productive lazy loop" encodeTrace [()],
    Axiom "encodeK lift triangle" "observeK . encodeK == eval at Lift" encodeKLift [-2, 0, 3],
    Axiom "encodeK composition triangle" "observeK . encodeK == eval at SigCompose" encodeKComposition [-2, 0, 3],
    Axiom "encodeK trace triangle" "observeK . encodeK == eval at SigTrace through mfix" encodeKTrace [()]
  ]

hyperTopic :: Verbosity -> IO [Bool]
hyperTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Hyper oracles: initial-syntax to final-encoding triangles"
  mapM (checkAxiom verbosity) hyperAxioms
