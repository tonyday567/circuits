module Axioma.Hyper
  ( hyperTopic,
  )
where

import Circuit.Axioma.Test (Axiom (..), Verbosity (..), assert, assertIO, checkAxiom)
import Circuit.Category (K (..), runK, (.))
import Circuit.Hyper
import Circuit.Syntax (SigCompose (..), Syntax (..), eval, (:+:) (..))
import Circuit.Trace (FreeTrace, SigTrace (..))
import Circuit.Traced (trace)
import Control.Monad (when)
import Data.Functor.Identity (Identity (..))
import Data.IORef (IORef, modifyIORef', newIORef, readIORef, writeIORef)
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

-- | A @K IO@ term with pre/body/post composition around a trace. Effects are
-- appended to the supplied log; input @5@ yields @27@ with log
-- @["pre","body","post"]@.
transcriptTerm :: IORef [String] -> FreeTrace (,) (K IO) Int Int
transcriptTerm logRef =
  Lift post . trace (Lift body) . Lift pre
  where
    append tag = modifyIORef' logRef (++ [tag])
    pre = K $ \x -> do
      append "pre"
      pure (x + 1)
    body = K $ \ ~(st, x) -> do
      append "body"
      pure (st, x * 4 + 3)
    post = K $ \y -> do
      append "post"
      pure y

-- | Compare the @K IO@ transcript produced by @observeK . encodeK@ with
-- @runK . eval@, checking both the value and the exact effect order.
encodeKEffectTranscript :: IO Bool
encodeKEffectTranscript = do
  logRef <- newIORef []
  let term = transcriptTerm logRef
  encodedValue <- observeK (encodeK term) 5
  encodedLog <- readIORef logRef
  writeIORef logRef []
  evaledValue <- runK (eval term) 5
  evaledLog <- readIORef logRef
  pure $
    encodedValue == 27
      && evaledValue == 27
      && encodedLog == ["pre", "body", "post"]
      && evaledLog == encodedLog

-- | Nested feedback: an inner trace lives inside the body of an outer trace.
-- Input @5@ yields @13@ with log @["outer-pre","inner-body","outer-post"]@.
nestedTranscriptTerm :: IORef [String] -> FreeTrace (,) (K IO) Int Int
nestedTranscriptTerm logRef =
  trace (Lift outerPost . inner . Lift outerPre)
  where
    append tag = modifyIORef' logRef (++ [tag])
    outerPre = K $ \ ~(_, x) -> do
      append "outer-pre"
      pure (x + 1)
    innerBody = K $ \ ~(st, z) -> do
      append "inner-body"
      pure (st, z * 2 + 1)
    inner = trace (Lift innerBody) :: FreeTrace (,) (K IO) Int Int
    outerPost = K $ \y -> do
      append "outer-post"
      pure (0 :: Int, y)

-- | Compare encoded and evaluated nested feedback transcripts for value and
-- non-commutative effect order.
nestedEncodeKEffectTranscript :: IO Bool
nestedEncodeKEffectTranscript = do
  logRef <- newIORef []
  let term = nestedTranscriptTerm logRef
  encodedValue <- observeK (encodeK term) 5
  encodedLog <- readIORef logRef
  writeIORef logRef []
  evaledValue <- runK (eval term) 5
  evaledLog <- readIORef logRef
  pure $
    encodedValue == 13
      && evaledValue == 13
      && encodedLog == ["outer-pre", "inner-body", "outer-post"]
      && evaledLog == encodedLog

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
    assertIO "K IO transcript: pre/body/post around trace gives 27 and [pre,body,post] through both paths" encodeKEffectTranscript,
    assertIO "K IO nested feedback transcript: trace around trace gives 13 and [outer-pre,inner-body,outer-post] through both paths" nestedEncodeKEffectTranscript,
    assert "function hyperfunction helpers: lift/observe/push/baseHyper/runHyper and pattern Hyper" hyperHelpersOk,
    assert "Kleisli hyperfunction helpers: liftK/observeK/pushK/baseK/runHyperK" hyperKHelpersOk
  ]

hyperTopic :: Verbosity -> IO [Bool]
hyperTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Hyper oracles: initial-syntax to final-encoding triangles"
  mapM (checkAxiom verbosity) hyperAxioms
