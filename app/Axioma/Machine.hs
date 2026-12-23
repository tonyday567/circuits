{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Core Channel and canonical Moore-runner oracles.
module Axioma.Machine
  ( machineTopic,
  )
where

import Axioma.Enum (allBoolFns)
import Axioma.Run (runAxiomRow)
import Circuit.Axioma.Test (Axiom, assert, assertIO, axiom)
import Circuit.Bimonoid (Copy (..), Discard (..))
import Circuit.Category (Category, K (..), Profunctor (..), runK, (.>))
import Circuit.Category qualified as Cat
import Circuit.Channel (Body, Channel (..), Lens, Moore, Optic (..), Poles, Pro (..), Step (..), applyLens, fold, fuse, lens, scan, seal, sealChannel, seed, seedChannel, tape)
import Circuit.Knot (Knot (..))
import Circuit.Syntax (run)
import Circuit.Tensor (Const (..), ConstInject (..), SemiTensor (..), Symmetric (..), innerSwap, payload, unitl)
import Circuit.Trace (OuterSwap (..), trace)
import Control.Exception (NonTermination, SomeException, evaluate, fromException, try)
import Data.Functor.Identity (Identity (..), runIdentity)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef, writeIORef)
import Data.Int (Int8)
import System.Timeout (timeout)

-- * Local factorisation corners

--
-- These reductions lived in "Circuit.Channel" until the API trim. They are
-- explanation, not API: each names one lane and one wiring, and the witnesses
-- below are the claims that keep them honest. 'fuse' is the only exported
-- conversion, so the four corners (lens, optic, pro, knot) and the two closed
-- runner assemblies are defined here, beside their oracles. Nothing outside
-- this module imports them.

-- | Hide a diagonal channel as a @Knot@. The arrow is unchanged and
-- 'Circuit.Trace.trace' is the only run that eliminates it; the hidden
-- channel type cannot be recovered or seeded from outside.
stepAsKnot :: Step t t s s arr a b -> Knot t arr a b
stepAsKnot (Step f) = Knot f

-- | Swap the two lanes at a symmetric tensor: the same raw arrow with the
-- channel and interface exchanged. The swap is an involution, and only one
-- lane choice body-factorises a given step.
swapLanes :: (Symmetric t arr) => Step t t ch ch' arr i o -> Step t t i o arr ch ch'
swapLanes (Step f) = Step (braid .> f .> braid)

-- | Glue two bodies through their shared @emit .> commit@ boundary. Not a
-- 'Category' composition: there is no unit body (committing and emitting at
-- @id@ would force the fresh channel to be two types at once), but fusion
-- still turns the assembly into composition,
-- @fuse (glue b1 b2) = fuse b1 .> fuse b2@.
glue :: (Category arr) => Body t t' old middle arr a b -> Body t' t'' middle new arr b c -> Body t t'' old new arr a c
glue (Channel c e) (Channel c' e') =
  Channel (c .> e .> c') e'

-- | Fanout a lens into a step: copy the package, view the old channel, swap
-- the view past the input, update the fresh channel, and discard the echoed
-- channel. The generic spelling (copy, innerSwap, discard, unitl) is the
-- fanout @\(ch, i) -> (update (ch, i), view ch)@ at the function corner.
lensAsStep ::
  forall arr ch ch' i o.
  (Symmetric (,) arr, OuterSwap (,) arr, Copy (,) arr ch, Discard (,) arr ch) =>
  Lens ch ch' arr i o ->
  Step (,) (,) ch ch' arr i o
lensAsStep (Channel update view) =
  Step
    ( tensor (copy .> tensor Cat.id view) Cat.id
        .> innerSwap
        .> tensor update Cat.id
        .> tensor Cat.id (tensor (discard @(,) :: arr ch ()) Cat.id .> (unitl @(,) :: arr ((), o) o))
    )

-- | Bust up an optic through its existential residual: focus on the old
-- channel, swap the output past the input, and rebuild the fresh channel.
opticAsStep :: (Symmetric t arr, OuterSwap t arr) => Optic t ch ch' arr i o -> Step t t ch ch' arr i o
opticAsStep (Optic focus rebuild) = Step (tensor focus Cat.id .> innerSwap .> tensor rebuild Cat.id)

-- | Bust up a pro by composing its three legs and cutting the output channel
-- at @Const@.
proAsStep :: (ConstInject arr) => Pro t ch ch' arr i o -> Step t Const ch ch' arr i o
proAsStep (Pro a n o) = Step (a .> n .> o .> constIn)

-- * Closed runner assemblies

--
-- The closed @Step (,) (,) () ()@ forms of 'scan' and 'fold'. They are
-- assembled from the runner primitives rather than exported by Channel: a
-- closed run is a runner choice, and the two named runners above already
-- express it for an exposed Moore channel.

-- | Plain fused transition of a 'Moore' channel, observing the post-commit
-- channel.
mooreStep :: Moore (,) ch (->) i o -> Step (,) (,) ch ch (->) i o
mooreStep (Channel c e) = Step (\(ch, i) -> let ch' = c (ch, i) in (ch', snd (e ch')))

-- | 'scan' as a closed @Step@ over lists, built as
-- @seed c0 (seal (tape (mooreStep m)))@ with the seed observation placed
-- first, so it agrees with 'scan' even on empty input.
scanAsStep :: ch -> Moore (,) ch (->) i o -> Step (,) (,) () () (->) [i] [o]
scanAsStep c0 m@(Channel _ e) =
  Step (\((), is) -> let ((), os) = runTape ((), is) in ((), observe c0 : os))
  where
    observe = snd . e
    Step runTape = seed c0 (seal (tape (mooreStep m)))

-- | 'fold' as a closed @Step@ over lists, through the same strict @foldl'@
-- commit path and with the single final emit, so a bottoming intermediate
-- commit is raised here too.
foldAsStep :: ch -> Moore (,) ch (->) i o -> Step (,) (,) () () (->) [i] o
foldAsStep c0 m = Step (\((), is) -> ((), fold c0 m is))

-- | A named 'Body' at the @(Const, (,))@ corner: 'commit' writes the
-- channel from the input alone (its length) — the @Const@ tick source
-- has no channel slot — and 'emit' emits the channel update alongside
-- the output. The leg types are chosen so the threading falsifier — a
-- step-2 commit reading step 1's emitted package — is a type error at
-- 'commit', not a silent carry.
memBody :: Body Const (,) Int Int (->) String Int
memBody = Channel (\(Const s) -> length s) (\ch -> (ch + 1, ch * 10))

-- | The two-step run, spelt out: each step commits its channel from its
-- own input alone; step 1's emitted package is bound and deliberately
-- dead. That dead binding is the memorylessness claim — a threading
-- runner would route it into step 2's commit.
twoStep :: Body Const (,) ch ch' (->) i o -> i -> i -> (o, o)
twoStep (Channel x g) i1 i2 =
  let (_c1', o1) = g (x (Const i1))
      (_c2', o2) = g (x (Const i2))
   in (o1, o2)

-- | Memorylessness, pinned by the run: step 2 is the fresh commit/emit
-- of @i2@ alone — swapping step 1's input changes step 1's output only.
-- The falsifier is any threading of the emitted channel into the next
-- commit: impossible at the @Const@-sourced leg's type, and the anchors
-- @(20, 40)@ vs @(30, 40)@ would break under any runner that carried
-- state forward.
threading :: Bool
threading =
  twoStep memBody "ab" "cdef" == (20, 40)
    && twoStep memBody "xyz" "cdef" == (30, 40)
    && snd (twoStep memBody "ab" "cdef") == fresh2
  where
    fresh2 = case memBody of
      Channel x g -> snd (g (x (Const "cdef")))

-- | A named 'Body' at the @(Const, Either)@ corner: 'commit' writes the
-- channel from the input alone; 'emit' evolves ('Left', the updated
-- channel) while the input is small and completes ('Right') once it is
-- not — the exit constructor a bare 'Moore' emit cannot say.
doneBody :: Body Const Either Int Int (->) Int Int
doneBody = Channel (\(Const i) -> i) (\ch -> if ch < 4 then Left (ch + 1) else Right ch)

-- | The 'Either' run: commit, emit, repeat. 'Left' logs the evolved
-- channel — never carried forward, per the @Const@ corner's
-- memorylessness — and the run continues; 'Right' terminates it, and
-- the remaining inputs are never committed.
runDone :: Body Const Either ch ch (->) i o -> [i] -> [Either ch o]
runDone (Channel x g) = go
  where
    go [] = []
    go (i : is) =
      let p = g (x (Const i))
       in p : case p of
            Left _ -> go is
            Right _ -> []

-- | Completion at the @(Const, 'Either')@ corner: an 'emit' returning
-- 'Right' terminates the run — @[Left 4, Right 5]@, the third input
-- never committed. The falsifier is a run that continues past the exit,
-- or reads the evolved channel back; either would break the anchor.
completion :: Bool
completion = runDone doneBody [3, 5, 7] == [Left 4, Right 5]

fusion :: Bool
fusion = case fuse memBody of
  Step f -> f (Const "abcd") == (5, 40)

slideCommit, slideEmit :: Body (,) Const Int Int (->) Int Int
slideCommit = Channel (uncurry (+) .> (* 10)) (Const . (+ 1))
slideEmit = Channel (uncurry (+)) ((* 10) .> (Const . (+ 1)))

linkSliding :: Bool
linkSliding = case (fuse slideCommit, fuse slideEmit) of
  (Step f, Step g) -> payload (f (3, 4)) == 71 && payload (f (3, 4)) == payload (g (3, 4))

emitFirst :: Channel Either Either Int Int Int Int (->) Int Int
emitFirst = Channel (either negate (+ 1)) (\i -> if even i then Left (i `div` 2) else Right (i * 10))

emitBeforeCommit :: Bool
emitBeforeCommit = case emitFirst of
  Channel c e -> (e .> c) 4 == -2 && (e .> c) 3 == 31

repeatedEmission :: IO Bool
repeatedEmission = do
  commits <- newIORef (0 :: Int)
  let channel =
        Channel
          (K (\(c, i) -> modifyIORef' commits (+ 1) >> pure (c + i)))
          (K (\c -> pure (Const (c * 10)))) ::
          Body (,) Const Int Int (K IO) Int Int
  case channel of
    Channel _ e -> do
      first <- runK e 3
      second <- runK e 4
      commitCount <- readIORef commits
      pure (first == Const 30 && second == Const 40 && commitCount == 0)

sumMachine :: Moore (,) Int (->) Int Int
sumMachine = Channel (uncurry (+)) (\c -> (c, c))

sumScanM :: Bool
sumScanM = scan 0 sumMachine [1, 2, 3] == [0, 1, 3, 6]

countingMachine :: Moore (,) (Int, Int) (->) Int (Int, Int)
countingMachine =
  Channel
    (\((count, total), input) -> (count + 1, total + input))
    (\channel -> (channel, channel))

seededCommitScan :: Bool
seededCommitScan =
  scan (0, 0) countingMachine [1, 2, 3]
    == [(0, 0), (1, 1), (2, 3), (3, 6)]

carryMachine :: Moore (,) Int (->) Int Int
carryMachine = Channel (uncurry (+)) (\channel -> (channel, channel * 10))

carryScanM :: Bool
carryScanM = scan 0 carryMachine [1, 2, 3] == [0, 10, 30, 60]

carryFoldM :: Bool
carryFoldM = fold 0 carryMachine [1, 2, 3] == 60

emptyMachine :: Moore (,) Int (->) Int Int
emptyMachine = Channel (error "scan ran commit on empty input") (\c -> (c, c))

emptyScanM :: Bool
emptyScanM = scan 0 emptyMachine [] == [0]

emptyFoldMachine :: Moore (,) Int (->) Int Int
emptyFoldMachine = Channel (error "fold ran commit on empty input") (\c -> (c, c))

emptyFoldM :: Bool
emptyFoldM = fold 0 emptyFoldMachine [] == 0

identityMachine :: Moore (,) s (->) s s
identityMachine = Channel snd (\c -> (c, c))

runIdentityMachine :: s -> [s] -> [s]
runIdentityMachine c0 = scan c0 identityMachine
{-# NOINLINE runIdentityMachine #-}

identityScanM :: IO Bool
identityScanM = do
  result <- timeout 1000000 $ evaluate (take 5 (runIdentityMachine 0 ([1 ..] :: [Int])) == [0, 1, 2, 3, 4])
  pure (result == Just True)

delayMachine :: Moore (,) (s, s) (->) s s
delayMachine = Channel (\((_, previous), input) -> (previous, input)) (\channel -> (channel, fst channel))

directDelayScan :: Bool
directDelayScan = scan (1 :: Int, 1) delayMachine [0, 1, 2] == [1, 1, 0, 1]

composeMachine ::
  Moore (,) s2 (->) b c ->
  Moore (,) s1 (->) a b ->
  Moore (,) (s1, s2) (->) a c
composeMachine (Channel commit2 emit2) (Channel commit1 emit1) =
  Channel
    ( \((channel1, channel2), input) ->
        let channel1' = commit1 (channel1, input)
            middle = snd (emit1 channel1')
            channel2' = commit2 (channel2, middle)
         in (channel1', channel2')
    )
    (\(channel1, channel2) -> ((channel1, channel2), snd (emit2 channel2)))

composedDelayScan :: Bool
composedDelayScan =
  let outputs :: [Int]
      outputs = scan ((2, 2), (1, 1)) (composeMachine delayMachine delayMachine) [0, 1, 2]
   in outputs == [1, 1, 2, 0]

lazyFoldRun :: Bool
lazyFoldRun = fold (error "fold forced the seed") lazyMachine [0, 1] == "done"
  where
    lazyMachine =
      Channel
        (\(_, _) -> ())
        (\c -> (c, "done")) ::
        Moore (,) () (->) Int String

scanFoldAgreement :: Bool
scanFoldAgreement =
  all
    (\inputs -> fold 0 sumMachine inputs == last (scan 0 sumMachine inputs))
    [[], [7], [1, 2, 3, 4]]

-- | Post-commit observations only: the elimination of 'scan' that drops the
-- seed observation, which has no separate library name.
scanPost :: ch -> Moore (,) ch (->) i o -> [i] -> [o]
scanPost ch0 machine xs = drop 1 (scan ch0 machine xs)

scanPostOnly :: Bool
scanPostOnly =
  scanPost 0 sumMachine [] == []
    && scanPost 0 sumMachine [7] == [7]
    && scanPost 0 sumMachine [1, 2, 3] == [1, 3, 6]
    && scanPost 0 sumMachine [1, 2, 3, 4] == [1, 3, 6, 10]

-- * Lane symmetry witnesses

-- | swapLanes is an involution, and the lane choice is real: the same arrow
-- Body-factorises in one orientation and transposes in the other.
laneSwap :: Bool
laneSwap =
  f (2, 3) == (5, 0)
    && swapped (3, 2) == (0, 5)
    && roundTrip (2, 3) == (5, 0)
    && bodyF (2, 3) == (5, 0)
  where
    step0 = Step (\(s, i) -> (s + i, 0))
    Step f = step0 :: Step (,) (,) Int Int (->) Int Int
    Step swapped = swapLanes step0 :: Step (,) (,) Int Int (->) Int Int
    Step roundTrip = swapLanes (swapLanes step0) :: Step (,) (,) Int Int (->) Int Int
    body = Channel (uncurry (+)) (\m -> (m :: Int, 0 :: Int)) :: Body (,) (,) Int Int (->) Int Int
    Step bodyF = fuse body

-- * Runner primitive witnesses

runClosed :: Step (,) (,) () () (->) a b -> a -> b
runClosed (Step f) a = snd (f ((), a))

tapeOutputs :: ch -> [i] -> Step (,) (,) ch ch (->) i o -> [o]
tapeOutputs c xs step = case seed c (seal (tape step)) of
  Step f -> let ((), os) = f ((), xs) in os

sharedTapeStep, readTapeStep :: Step (,) (,) Int Int (->) Int Int
sharedTapeStep = Step (\(_, i) -> (i, i))
readTapeStep = Step (\(s, _) -> (s, s))

-- | tape, seed, and seal apply to a channel and eliminate it at the unit.
runnerPrimitives :: Bool
runnerPrimitives =
  taped == (6, [1, 3, 6])
    && seeded == (15, 15)
    && dropped == ((), 7)
    && seededChannel == 15
    && sealedChannel == ((), 3)
  where
    inc = Step (\(c, i) -> (c + i, c + i)) :: Step (,) (,) Int Int (->) Int Int
    Step tapeFn = tape inc :: Step (,) (,) Int Int (->) [Int] [Int]
    taped = tapeFn (0, [1, 2, 3 :: Int])
    seeded = case seed 10 inc of Step f -> f ((), 5)
    dropped = case seal inc of Step f -> f (3, 4)
    incBody = Channel (uncurry (+)) (\c -> (c, c)) :: Body (,) (,) Int Int (->) Int Int
    seededChannel = case seedChannel 10 incBody of Channel c _ -> c ((), 5)
    sealedChannel = case sealChannel incBody of Channel _ e -> e 3

-- | The body-level primitives and their step corollaries agree: seeding the
-- pre-channel and sealing the emitted channel of a body is the same run as
-- fusing it and applying 'seed' then 'seal'. The slot facts are also pinned:
-- seeding touches @prei@ only and leaves the emit leg alone, sealing touches
-- @posto@ only and leaves commit alone.
channelStepAgreement :: Bool
channelStepAgreement =
  all agrees [0, 4, -3]
    && (case seedChannel 10 body of Channel c _ -> c ((), 7)) == 17
    && (case sealChannel body of Channel _ e -> e 5) == ((), 10)
  where
    body = Channel (uncurry (+)) (\n -> (n, n * 2)) :: Body (,) (,) Int Int (->) Int Int
    agrees i =
      (case sealChannel (seedChannel 10 body) of Channel c e -> e (c ((), i)))
        == (case seal (seed 10 (fuse body)) of Step f -> f ((), i))

-- * Echo witnesses

-- | A 'Moore' at @(,)@ and the diagonal 'Lens' are the same type, so a Moore
-- machine is a lens whose view is the channel it holds.
asLens :: Moore (,) Int (->) Int Int -> Lens Int Int (->) Int Int
asLens = id

mooreIsLens :: Bool
mooreIsLens =
  let (view3, put) = applyLens (asLens sumMachine) 3
   in view3 == 3 && put 4 == 7 && put (-1) == 2

-- | 'seal' is the one projection back to the unit: sealing an echoing step
-- gives the older @()@-emitting form and keeps the output.
sealEcho :: Bool
sealEcho =
  case seal (Step (\(c, i) -> (c + i, c * 2)) :: Step (,) (,) Int Int (->) Int Int) of
    Step f -> f (3, 4) == ((), 6)

-- | scanAsStep and foldAsStep are the closed Step (,) (,) () () forms of
-- scan and fold, including the seed observation and empty-input cases.
closedRunnerAgreement :: Bool
closedRunnerAgreement =
  all
    ( \inputs ->
        runClosed (scanAsStep 0 sumMachine) inputs == scan 0 sumMachine inputs
          && runClosed (foldAsStep 0 sumMachine) inputs == fold 0 sumMachine inputs
    )
    [[], [7], [1, 2, 3, 4]]

-- | A machine whose first commit bottoms, whose second commit ignores the old
-- channel, and whose emit returns the channel. The final observation is
-- demanded, so a strict commit path must force the first commit and raise.
bottomingMachine :: Moore (,) Int (->) Int Int
bottomingMachine =
  Channel
    ( \(_, i) ->
        if i == 0
          then 7
          else error "intermediate commit demanded"
    )
    (\ch -> (ch, ch))

-- | Both fold and the closed foldAsStep raise on the bottoming intermediate
-- commit instead of returning the final observation @7@ from a later commit
-- that ignored the recursive channel. Bounded with timeout to avoid hanging.
bottomingFoldCheck :: IO Bool
bottomingFoldCheck = do
  viaFoldM <-
    timeout 1000000 (try (evaluate (fold 0 bottomingMachine [1, 0])) :: IO (Either SomeException Int))
  viaStep <-
    timeout 1000000 (try (evaluate (runClosed (foldAsStep 0 bottomingMachine) [1, 0])) :: IO (Either SomeException Int))
  pure (raises viaFoldM && raises viaStep)
  where
    raises (Just (Left _)) = True
    raises _ = False

-- | tape respects the shared sequential channel (Step Category composition);
-- tapping each step separately reseeds, giving the paired-channel answer.
tapeSharedPaired :: Bool
tapeSharedPaired =
  tapeOutputs 0 [1, 2, 3] (sharedTapeStep .> readTapeStep) == [1, 2, 3]
    && finalChannel == 3
    && tapeOutputs finalChannel [1, 2, 3] readTapeStep == [3, 3, 3]
  where
    finalChannel = case tape sharedTapeStep of Step f -> fst (f (0, [1, 2, 3]))

-- * Glue, optic, and pro assembly witnesses

-- | Glue assembles two bodies through their shared emit/commit boundary; the
-- fused run agrees with the explicit sliding of the middle legs, and the
-- assembled body has no categorical identity.
glueOk :: Bool
glueOk =
  (c (2, 3), e False) == (False, (False, 'F'))
    && (fused (2, 3), p (k (2, 3))) == ((False, 'F'), (False, 'F'))
    && (c (-1, 4), e True) == (False, (True, 'T'))
  where
    first = Channel (\(n, a) -> show (n + a)) (\s -> (s, length s)) :: Body (,) (,) Int String (->) Int Int
    second = Channel (\(s, n) -> odd (length s + n)) (\b -> (b, if b then 'T' else 'F')) :: Body (,) (,) String Bool (->) Int Char
    Channel c e = glue first second
    Step fused = fuse (glue first second)
    Channel c0 e0 = first
    Channel c1 e1 = second
    Channel k p = Channel c0 (e0 .> c1 .> e1) :: Channel (,) (,) Int String String Bool (->) Int Char

-- | An optic factors a step through an existential residual: focus emits the
-- output and residual, the residual is swapped past the input, and rebuild
-- consumes it with the input. Distinct inputs pin the residual direction.
opticOk :: Bool
opticOk =
  (f (3, 4), f (5, 2)) == ((7, 6), (7, 10))
  where
    ob = Optic (\c -> (c, c * 2)) (uncurry (+)) :: Optic (,) Int Int (->) Int Int
    Step f = opticAsStep ob

-- | A pro step composes pre, pmap, and post and eliminates the output channel
-- at Const. Distinct inputs pin the composition order.
proOk :: Bool
proOk =
  payload (f (3, 4)) == 71
    && payload (f (1, 2)) == 31
  where
    pb = Pro (uncurry (+)) (* 10) (+ 1) :: Pro (,) Int Int (->) Int Int
    Step f = proAsStep pb

-- * Channel story witnesses

-- | A non-boolean separated body with distinct channel and interface types:
-- channel @Int -> String@, interface @Char -> Int@.
seamBody :: Body (,) (,) Int String (->) Char Int
seamBody = Channel (\(n, c) -> show n ++ [c]) (\s -> (s, length s))

-- | Fused and separated forms share the same two-lane body and structural
-- wiring; the separated form additionally exposes legs.
seamFusedSeparated :: Bool
seamFusedSeparated =
  case (seamBody, fuse seamBody) of
    (Channel commitLeg emitLeg, Step fused) ->
      all
        ( \(n, c) ->
            let committed = commitLeg (n, c)
             in fused (n, c) == emitLeg committed
                  && committed == show n ++ [c]
        )
        [(0, 'a'), (7, 'x'), (-3, 'z')]

-- | The same update/view pair shows the observation schedule difference:
-- 'lensAsStep' observes the old channel; 'fuse' observes the fresh one.
seamLens :: Lens Int String (->) Char Int
seamLens = lens (\n -> n * 100) (\n c -> show n ++ [c])

seamFreshBody :: Body (,) (,) Int String (->) Char Int
seamFreshBody = Channel (\(n, c) -> show n ++ [c]) (\s -> (s, length s))

seamObservationSchedule :: Bool
seamObservationSchedule =
  case (lensAsStep seamLens, fuse seamFreshBody) of
    (Step oldState, Step freshState) ->
      oldState (7, 'x') == ("7x", 700)
        && freshState (7, 'x') == ("7x", 2)
        && oldState (7, 'x') /= freshState (7, 'x')

-- | Productive pair feedback: a non-boolean channel and interface.
seamProductive :: Step (,) (,) [Int] [Int] (->) Char [Int]
seamProductive = Step $ \(history, c) ->
  let n = fromEnum c
      history' = n : history
   in (history', take 3 history')

seamProductiveEq :: Bool
seamProductiveEq = case seamProductive of
  Step f ->
    let viaKnot = run (stepAsKnot (Step f)) 'a'
        direct = trace f 'a'
     in viaKnot == direct && direct == [97, 97, 97]

-- | Terminating Either feedback: the knot run and direct trace agree.
seamEither :: Step Either Either Int Int (->) Char String
seamEither = Step (either next start)
  where
    start c = Left (fromEnum c `mod` 4)
    next n = if n >= 4 then Right ("done:" ++ show n) else Left (n + 1)

seamEitherEq :: Bool
seamEitherEq = case seamEither of
  Step f ->
    let viaKnot = run (stepAsKnot (Step f)) 'a'
        direct = trace f 'a'
     in viaKnot == direct && direct == "done:4"

-- | Unproductive pair feedback: the body demands its recursive channel to
-- produce the output, so the run cannot be observed.
seamUnproductive :: Step (,) (,) [Int] [Int] (->) Char [Int]
seamUnproductive = Step $ \(history, _) -> (history, history)

-- | Bounded observation of an unproductive seam. Only intended nontermination
-- (GHC 'NonTermination') or a bounded timeout is accepted; any ordinary
-- exception fails.
seamNonterminationAccepted :: forall a. a -> IO Bool
seamNonterminationAccepted result = do
  outcome <-
    try (timeout 2000000 (evaluate result)) ::
      IO (Either SomeException (Maybe a))
  pure $ case outcome of
    Left e -> case fromException e :: Maybe NonTermination of
      Just _ -> True
      Nothing -> False
    Right Nothing -> True
    Right (Just _) -> False

seamUnproductiveCheck :: IO Bool
seamUnproductiveCheck =
  seamNonterminationAccepted (take 1 (run (stepAsKnot seamUnproductive) 'a'))

-- | Negative control for 'seamUnproductiveCheck': an ordinary 'ErrorCall' is
-- an unrelated exception and must not be classified as intended
-- nontermination.
seamOrdinaryExceptionRejected :: IO Bool
seamOrdinaryExceptionRejected =
  not <$> seamNonterminationAccepted (error "ordinary ErrorCall" :: [Int])

-- | An effectful (Kleisli) channel witness: both runs execute the same body
-- and make the same number of IO steps.
seamEffectful :: IO Bool
seamEffectful = do
  ref <- newIORef (0 :: Int)
  let body =
        K $ \(input :: Either Int Char) -> do
          modifyIORef' ref (+ 1)
          pure $ case input of
            Right c -> Left (fromEnum c `mod` 4)
            Left n -> if n >= 4 then Right ("done:" ++ show n) else Left (n + 1)
      step = Step body :: Step Either Either Int Int (K IO) Char String
  viaKnot <- runK (run (stepAsKnot step)) 'a'
  knotSteps <- readIORef ref
  writeIORef ref 0
  direct <- runK (trace body) 'a'
  directSteps <- readIORef ref
  pure $
    viaKnot == direct
      && direct == "done:4"
      && knotSteps > 0
      && knotSteps == directSteps

-- * Finite-enumeration boundary witnesses

-- | A nonzero-singleton bounded enumeration whose sole value has
-- @fromEnum = -1@.
data NegSingleton = NegSingleton
  deriving (Eq, Show)

instance Bounded NegSingleton where
  minBound = NegSingleton
  maxBound = NegSingleton

instance Enum NegSingleton where
  fromEnum NegSingleton = -1
  toEnum (-1) = NegSingleton
  toEnum other = error ("NegSingleton.toEnum: " ++ show other)

-- | A negative-based bounded enumeration with @fromEnum@ values @-1, 0, 1@.
data NegBased = NegOne | ZeroBased | PosOne
  deriving (Eq, Show)

instance Bounded NegBased where
  minBound = NegOne
  maxBound = PosOne

instance Enum NegBased where
  fromEnum NegOne = -1
  fromEnum ZeroBased = 0
  fromEnum PosOne = 1
  toEnum (-1) = NegOne
  toEnum 0 = ZeroBased
  toEnum 1 = PosOne
  toEnum other = error ("NegBased.toEnum: " ++ show other)

-- | Boundary witnesses for 'allBoolFns': a nonzero-singleton negative
-- enumeration, a negative-based three-value enumeration, and an 'Int8'
-- prefix evaluated only at @minBound@ and @maxBound@ (never forcing the full
-- @2^256@ function list).
enumerationBoundaryOk :: Bool
enumerationBoundaryOk =
  let singletonFns = allBoolFns :: [NegSingleton -> Bool]
      negBasedFns = allBoolFns :: [NegBased -> Bool]
      int8Sample = take 2 (allBoolFns :: [Int8 -> Bool])
   in length singletonFns == 2
        && map ($ NegSingleton) singletonFns == [False, True]
        && length negBasedFns == 8
        && map ($ NegOne) negBasedFns == [False, False, False, False, True, True, True, True]
        && map ($ PosOne) negBasedFns == [False, True, False, True, False, True, False, True]
        && length int8Sample == 2
        && map ($ minBound) int8Sample == [False, False]
        && map ($ maxBound) int8Sample == [False, True]

-- * Output structure: Functor, Foldable, Traversable

-- These are the laws under test, so the simplifications HLint would make on
-- @fmap id@ and on @foldMap@ after @fmap@ are the witnesses, not noise.
{- HLINT ignore "Functor law" -}
{- HLINT ignore "Fuse foldMap/fmap" -}
{- HLINT ignore "Use map once" -}

-- | A container-returning arrow for the output-structure fixture.
--
-- The output instances constrain @Foldable (arr (t ch i))@ — the arrow's
-- *result*.  'K m' cannot serve that: @K m (t ch i)@ is
-- @(t ch i) -> m (t' ch' o)@, a function type, and @Foldable ((->) x)@ does
-- not exist.  @Bag m@ ignores its input and returns @m b@, so @Bag []@ gives a
-- real payload to fold and traverse.
newtype Bag m a b = Bag (m b)

instance (Functor m) => Functor (Bag m a) where
  fmap f (Bag xs) = Bag (fmap f xs)

instance (Foldable m) => Foldable (Bag m a) where
  foldMap f (Bag xs) = foldMap f xs

instance (Traversable m) => Traversable (Bag m a) where
  traverse f (Bag xs) = Bag <$> traverse f xs

-- | A function-corner step used by the Functor laws: @(c, i) -> (c + i, c * 2)@.
stepF :: Step (,) (,) Int Int (->) Int Int
stepF = Step (\(c, i) -> (c + i, c * 2))

-- | A function-corner body used by the Channel laws: commit @(c,i) -> c + i@,
-- emit @c -> (c, c * 10)@.
channelF :: Body (,) (,) Int Int (->) Int Int
channelF = Channel (uncurry (+)) (\c -> (c, c * 10))

-- | A step whose arrow result is a list of observations (@Bag []@), so the
-- fold and traverse instances have a payload to act on.
bagStep :: Step (,) (,) () () (Bag []) () Int
bagStep = Step (Bag [((), 1), ((), 2), ((), 3)])

-- | A body over the same container arrow. Commit carries a payload too, so a
-- mutation that folds or maps commit is observable.
bagChannel :: Channel (,) (,) () Int () () (Bag []) () Int
bagChannel = Channel (Bag [10]) (Bag [((), 1), ((), 2)])

stepFunctorLaws :: Bool
stepFunctorLaws =
  let run st = case st of Step h -> h (3, 4)
      idLaw = run (fmap id stepF) == run stepF
      compLaw =
        run (fmap ((+ 1) . (* 2)) stepF)
          == run (fmap (+ 1) (fmap (* 2) stepF))
      channelKept = fst (run (fmap (+ 100) stepF)) == 7
      observationMapped = snd (run (fmap (+ 100) stepF)) == 106
   in idLaw && compLaw && channelKept && observationMapped

channelFunctorLaws :: Bool
channelFunctorLaws =
  let run ch = case ch of Channel c e -> (c (3, 4), e 3)
      idLaw = run (fmap id channelF) == run channelF
      compLaw =
        run (fmap ((+ 1) . (* 2)) channelF)
          == run (fmap (+ 1) (fmap (* 2) channelF))
      commitKept = fst (run (fmap (+ 100) channelF)) == 7
      emitMapped = snd (run (fmap (+ 100) channelF)) == (3, 130)
   in idLaw && compLaw && commitKept && emitMapped

-- | @Body@, @Moore@, @Lens@ and @Poles@ all reach the one @Channel@ instance;
-- their channels and commit legs stay put while the observation moves.
inheritedCorners :: Bool
inheritedCorners =
  let moore = fmap (* 2) (Channel (uncurry (+)) (\c -> (c, c)) :: Moore (,) Int (->) Int Int)
      lensOut = fmap not (lens even (\n c -> replicate n c) :: Lens Int String (->) Char Bool)
      polesOut = fmap (+ 1) (Channel (const ()) (const (Const (42 :: Int))) :: Poles () (->) () Int)
   in case (moore, lensOut, polesOut) of
        (Channel mc me, Channel _ le, Channel _ pe) ->
          scan 0 moore [1, 2] == [0, 2, 6]
            && mc (0, 1) == 1
            && me 3 == (3, 6)
            && le 3 == (3, True)
            && case pe () of Const n -> n == 43

-- | The fold meets the emitted tensor: @foldMap@ over the step equals folding
-- the emitted observations directly, and never sees the commit payload.
foldObservesOutput :: Bool
foldObservesOutput =
  let direct = foldMap (foldMap (: [])) [((), 1), ((), 2), ((), 3)] :: [Int]
      viaStep = foldMap (: []) bagStep
      viaBody = foldMap (: []) bagChannel
      viaMapped = foldMap (: []) (fmap (+ 100) bagChannel)
      commitPayload =
        case commit bagChannel of
          Bag xs -> xs == [10]
   in viaStep == direct
        && viaBody == [1, 2]
        && viaMapped == [101, 102]
        && commitPayload

-- | Traversal sequences effects inside the observations: identity is the
-- identity, effects compose in visit order, and the emitted channel and commit
-- are preserved.
traverseObservesOutput :: Bool
traverseObservesOutput =
  let identityLaw =
        foldMap (: []) (runIdentity (traverse Identity bagStep)) == foldMap (: []) bagStep
      order =
        map (foldMap (: [])) (traverse (\x -> [x, x * 10]) bagStep)
          == [ [1, 2, 3],
               [1, 2, 30],
               [1, 20, 3],
               [1, 20, 30],
               [10, 2, 3],
               [10, 2, 30],
               [10, 20, 3],
               [10, 20, 30]
             ]
      composes =
        map (foldMap (: [])) (map (fmap (+ 1)) (traverse (\x -> [x, x * 10]) bagStep))
          == map (foldMap (: [])) (traverse (\x -> [x + 1, x * 10 + 1]) bagStep)
      channelPreserved =
        let results = traverse (\x -> [x, x + 100]) bagChannel
            commits = [c | Channel (Bag c) _ <- results]
            payloads = [e | Channel _ (Bag e) <- results]
         in length results == 4
              && commits == replicate 4 [10]
              && payloads
                == [ [((), 1), ((), 2)],
                     [((), 1), ((), 102)],
                     [((), 101), ((), 2)],
                     [((), 101), ((), 102)]
                   ]
   in identityLaw && order && composes && channelPreserved

-- | The named mutations: mapping the channel lane, mapping commit, dropping
-- observations, and substituting input traversal for output traversal each
-- differ from the honest reading at a concrete point.
outputStructureMutations :: Bool
outputStructureMutations =
  let runStep st = case st of Step h -> h (3, 4)
      mapChannelInstead =
        case stepF of
          Step h -> Step (fmap (\(c, i) -> (c + 100, i)) h)
      runChannel ch = case ch of Channel c e -> (c (3, 4), e 3)
      mapEmitChannelInstead =
        case channelF of
          Channel c e -> Channel c (\x -> let (ch, o) = e x in (ch + 100, o))
      dropObservations = foldMap (const []) bagStep == ([] :: [Int])
      inputTraversalDiffers =
        case (fmap (+ 1) (Step (\(c, i) -> (c + i, c + i)) :: Step (,) (,) Int Int (->) Int Int), tape (Step (\(c, i) -> (c + i, c + i)) :: Step (,) (,) Int Int (->) Int Int)) of
          (Step mapped, Step taped) ->
            mapped (0, 1) == (1, 2)
              && taped (0, [1, 2, 3 :: Int]) == (6, [1, 3, 6])
   in runStep mapChannelInstead /= runStep (fmap (+ 1) stepF)
        && runChannel mapEmitChannelInstead /= runChannel (fmap (+ 1) channelF)
        && dropObservations
        && inputTraversalDiffers

-- * Profunctor witnesses

profunctorPoints :: [(Int, Int)]
profunctorPoints = [(0, 0), (3, 4), (-2, 5)]

-- | The second-lane tensor action at a second base preserves identity.
tensorLaneIdentityK :: (Int, Int) -> Bool
tensorLaneIdentityK p =
  runK (tensor Cat.id Cat.id :: K [] (Int, Int) (Int, Int)) p
    == runK Cat.id p

-- | The second-lane tensor action at a second base preserves composition, with
-- a concrete expected result as an anchor.
tensorLaneCompositionK :: (Int, Int) -> Bool
tensorLaneCompositionK p =
  runK direct p == runK staged p
    && runK direct p == [(fst p, g (f (snd p)))]
  where
    direct = tensor Cat.id (Cat.function (g . f)) :: K [] (Int, Int) (Int, Int)
    staged =
      (tensor Cat.id (Cat.function f) .> tensor Cat.id (Cat.function g)) ::
        K [] (Int, Int) (Int, Int)
    f = (+ 1) :: Int -> Int
    g = (* 2) :: Int -> Int

-- | A branching Kleisli body: both legs have multiple results, so the profunctor
-- laws are exercised at a base other than functions.
kProfunctorBody :: Body (,) (,) Int Int (K []) Int Int
kProfunctorBody =
  Channel
    (K (\(c, i) -> [c + i, c * i]))
    (K (\c -> [(c, c + 1), (c, c * 2)]))

runKProfunctorBody :: Body (,) (,) Int Int (K []) Int Int -> Int -> Int -> ([Int], [(Int, Int)])
runKProfunctorBody (Channel c e) ch i = (runK c (ch, i), runK e ch)

channelProfunctorLaws :: (Int, Int) -> Bool
channelProfunctorLaws (c, x) =
  runKProfunctorBody (dimap id id kProfunctorBody) c x
    == runKProfunctorBody kProfunctorBody c x
    && runKProfunctorBody (dimap (f . g) (h . j) kProfunctorBody) c x
      == runKProfunctorBody (dimap g h (dimap f j kProfunctorBody)) c x
    && runKProfunctorBody (lmap f kProfunctorBody) c x
      == runKProfunctorBody (dimap f id kProfunctorBody) c x
    && runKProfunctorBody (rmap h kProfunctorBody) c x
      == runKProfunctorBody (dimap id h kProfunctorBody) c x
  where
    f = (+ 1) :: Int -> Int
    g = (* 2) :: Int -> Int
    h = (+ 3) :: Int -> Int
    j = (* 4) :: Int -> Int

-- | Input mapping happens before commit and output mapping after emit. These
-- exact branching results would change if either map were dropped or reversed.
channelProfunctorAnchor :: Bool
channelProfunctorAnchor =
  runKProfunctorBody (dimap (+ 1) (* 2) kProfunctorBody) 3 4
    == ([8, 15], [(3, 8), (3, 12)])

kProfunctorStep :: Step (,) (,) Int Int (K []) Int Int
kProfunctorStep = fuse kProfunctorBody

runKProfunctorStep :: Step (,) (,) Int Int (K []) Int Int -> Int -> Int -> [(Int, Int)]
runKProfunctorStep (Step s) c i = runK s (c, i)

stepProfunctorLaws :: (Int, Int) -> Bool
stepProfunctorLaws (c, x) =
  runKProfunctorStep (dimap id id kProfunctorStep) c x
    == runKProfunctorStep kProfunctorStep c x
    && runKProfunctorStep (dimap (f . g) (h . j) kProfunctorStep) c x
      == runKProfunctorStep (dimap g h (dimap f j kProfunctorStep)) c x
    && runKProfunctorStep (lmap f kProfunctorStep) c x
      == runKProfunctorStep (dimap f id kProfunctorStep) c x
    && runKProfunctorStep (rmap h kProfunctorStep) c x
      == runKProfunctorStep (dimap id h kProfunctorStep) c x
  where
    f = (+ 1) :: Int -> Int
    g = (* 2) :: Int -> Int
    h = (+ 3) :: Int -> Int
    j = (* 4) :: Int -> Int

-- | The fused step runs both branching legs and maps only the interface.
stepProfunctorAnchor :: Bool
stepProfunctorAnchor =
  runKProfunctorStep (dimap (+ 1) (* 2) kProfunctorStep) 3 4
    == [(8, 18), (8, 32), (15, 32), (15, 60)]

profunctorOptic :: Optic (,) Int Int (->) Int Int
profunctorOptic = Optic (\c -> (c, c * 2)) (uncurry (+))

runProfunctorOptic :: Optic (,) Int Int (->) Int Int -> Int -> Int -> (Int, Int)
runProfunctorOptic o c i = case opticAsStep o of
  Step f -> f (c, i)

opticProfunctorLaws :: (Int, Int) -> Bool
opticProfunctorLaws (c, x) =
  runProfunctorOptic (dimap id id profunctorOptic) c x
    == runProfunctorOptic profunctorOptic c x
    && runProfunctorOptic (dimap (f . g) (h . j) profunctorOptic) c x
      == runProfunctorOptic (dimap g h (dimap f j profunctorOptic)) c x
    && runProfunctorOptic (lmap f profunctorOptic) c x
      == runProfunctorOptic (dimap f id profunctorOptic) c x
    && runProfunctorOptic (rmap h profunctorOptic) c x
      == runProfunctorOptic (dimap id h profunctorOptic) c x
  where
    f = (+ 1) :: Int -> Int
    g = (* 2) :: Int -> Int
    h = (+ 3) :: Int -> Int
    j = (* 4) :: Int -> Int

-- | Focus maps the old output and rebuild maps the new input back to the old
-- input: @(3, 4)@ maps to a fresh channel @8@ and output @12@.
opticProfunctorAnchor :: Bool
opticProfunctorAnchor =
  runProfunctorOptic (dimap (+ 1) (* 2) profunctorOptic) 3 4 == (8, 12)

profunctorPro :: Pro (,) Int Int (->) Int Int
profunctorPro = Pro (uncurry (+)) (* 10) (+ 1)

runProfunctorPro :: Pro (,) Int Int (->) Int Int -> Int -> Int -> Int
runProfunctorPro p c i = case proAsStep p of
  Step f -> payload (f (c, i))

proProfunctorLaws :: (Int, Int) -> Bool
proProfunctorLaws (c, x) =
  runProfunctorPro (dimap id id profunctorPro) c x
    == runProfunctorPro profunctorPro c x
    && runProfunctorPro (dimap (f . g) (h . j) profunctorPro) c x
      == runProfunctorPro (dimap g h (dimap f j profunctorPro)) c x
    && runProfunctorPro (lmap f profunctorPro) c x
      == runProfunctorPro (dimap f id profunctorPro) c x
    && runProfunctorPro (rmap h profunctorPro) c x
      == runProfunctorPro (dimap id h profunctorPro) c x
  where
    f = (+ 1) :: Int -> Int
    g = (* 2) :: Int -> Int
    h = (+ 3) :: Int -> Int
    j = (* 4) :: Int -> Int

-- | Pre maps the input, post maps the output, and pmap stays in the middle:
-- @(3 + (4 + 1)) * 10 + 1 = 81@, then the output map gives @162@.
proProfunctorAnchor :: Bool
proProfunctorAnchor =
  runProfunctorPro (dimap (+ 1) (* 2) profunctorPro) 3 4 == 162

machineAxioms :: [Axiom]
machineAxioms =
  [ assert "body fusion composes commit then emit" fusion,
    assert "scan emits the initial zero and every subsequent sum" sumScanM,
    assert "scan observes the initial channel then performs one commit per input" seededCommitScan,
    assert "scan empty input emits the seed without commit" emptyScanM,
    assertIO "scan identity emits the seed and an infinite-input prefix" identityScanM,
    assert "scan carries commit-produced channels rather than observations" carryScanM,
    assert "fold observes the final commit-produced channel" carryFoldM,
    assert "fold empty input emits the seed without commit" emptyFoldM,
    assert "fold agrees with the final scan observation" scanFoldAgreement,
    assert "scanPost observes only post-commit channels (empty input gives no observation)" scanPostOnly,
    assert "fold does not force a seed its commits ignore" lazyFoldRun,
    assert "scan restores a direct delay channel" directDelayScan,
    assert "scan restores delay1 1 . delay1 2 as [1,1,2,0]" composedDelayScan,
    assert "tape, seed, and seal act on the channel and eliminate it at the unit" runnerPrimitives,
    assert "seedChannel/sealChannel touch prei/posto and agree with the step corollaries" channelStepAgreement,
    assert "Moore at (,) is the diagonal Lens: applyLens views the channel it holds" mooreIsLens,
    assert "seal projects an echoing step back to the unit and keeps its output" sealEcho,
    assert "scanAsStep and foldAsStep agree with scan and fold (including empty input)" closedRunnerAgreement,
    assertIO "fold and foldAsStep raise on a demanded bottoming intermediate commit" bottomingFoldCheck,
    assert "allBoolFns handles negative-based and singleton enums plus Int8 boundaries lazily" enumerationBoundaryOk,
    assert "tape threads the shared channel: composition gives [1,2,3], reseeding gives [3,3,3]" tapeSharedPaired,
    assert "Step fmap: identity and composition hold and only the observation moves" stepFunctorLaws,
    assert "Channel fmap: identity and composition hold; commit and channel stay" channelFunctorLaws,
    assert "Body, Moore, Lens and Poles inherit the single Channel Functor" inheritedCorners,
    assert "foldMap observes only the emitted tensor and agrees with folding it directly" foldObservesOutput,
    assert "traverse sequences output effects, preserves order, and keeps commit and channel" traverseObservesOutput,
    assert "output-structure mutations are observable: channel map, commit map, dropped observations, input traversal" outputStructureMutations,
    axiom "K [] tensor lane identity" "tensor id id == id at a second base" tensorLaneIdentityK profunctorPoints,
    axiom "K [] tensor lane composition" "tensor id (g . f) == tensor id f .> tensor id g, with a concrete result" tensorLaneCompositionK profunctorPoints,
    axiom "Channel profunctor laws over branching K []" "identity, composition, and lmap/rmap defaults hold on both legs" channelProfunctorLaws profunctorPoints,
    assert "Channel profunctor maps commit input and emit output in the expected direction" channelProfunctorAnchor,
    axiom "Step profunctor laws over branching K []" "identity, composition, and lmap/rmap defaults hold on the fused body" stepProfunctorLaws profunctorPoints,
    assert "Step profunctor maps the fused input and output in the expected direction" stepProfunctorAnchor,
    axiom "Optic profunctor laws through its fused step" "identity, composition, and lmap/rmap defaults preserve the residual wiring" opticProfunctorLaws profunctorPoints,
    assert "Optic profunctor maps focus output and rebuild input in the expected direction" opticProfunctorAnchor,
    axiom "Pro profunctor laws through its fused step" "identity, composition, and lmap/rmap defaults preserve pmap" proProfunctorLaws profunctorPoints,
    assert "Pro profunctor maps pre input and post output in the expected direction" proProfunctorAnchor,
    assert "swapLanes is an involution and only one lane choice Body-factorises f" laneSwap,
    assert "a link slides between commit and emit without changing fusion" linkSliding,
    assertIO "emit repeats without running commit" repeatedEmission,
    assert "a general channel permits emit before commit where its interfaces align" emitBeforeCommit,
    assert "const-corner body at (,) is memoryless: step 2 is the fresh commit/emit; threading breaks the anchors" threading,
    assert "const-corner body at Either: an emit returning Right terminates the run" completion,
    assert "fused and separated forms share the two-lane body with independent legs" seamFusedSeparated,
    assert "glue assembles bodies through the emit/commit boundary with fused agreement" glueOk,
    assert "opticAsStep swaps the residual past the input and rebuilds" opticOk,
    assert "proAsStep composes its three legs and injects at Const" proOk,
    assert "lensAsStep observes the old channel while fuse observes the fresh channel" seamObservationSchedule,
    assert "Step/Knot seam: productive pair feedback agrees with trace" seamProductiveEq,
    assert "Step/Knot seam: terminating Either feedback agrees with trace" seamEitherEq,
    assertIO "productive pair feedback is observable; unproductive feedback raises NonTermination or times out" seamUnproductiveCheck,
    assertIO "an ordinary ErrorCall is not accepted as unproductive nontermination" seamOrdinaryExceptionRejected,
    assertIO "Step/Knot seam: effectful K IO Either feedback agrees with trace" seamEffectful
  ]

machineTopic :: IO [Bool]
machineTopic = do
  putStrLn "Machine oracles"
  mapM runAxiomRow machineAxioms
