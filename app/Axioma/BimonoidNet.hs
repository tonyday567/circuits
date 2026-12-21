{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}

-- | Bimonoid net oracles.
--
-- The law checked here: the fan-in / fan-out shape of a bimonoid net cannot
-- change its result, because 'SigMerge' is commutative and associative and
-- 'SigCopy' with 'SigDiscard' is the identity. Concrete folds, sharded
-- fan-outs, regrouping, and copy/discard are checked on sums of 'Integer'
-- under @(+)@, and wiring-level 'Net' terms (copy, tensor, braid, merge, and
-- a fan-out/shard pipeline) are built with the structural instances and
-- evaluated through 'run'.
--
-- Mutation note ⟜ The negative-control row is the falsifier. A merge that
-- keeps its left operand has the same channel type but is not a commutative
-- bimonoid and disagrees by value, so a green suite here is a green suite
-- that could have been red.
module Axioma.BimonoidNet
  ( bimonoidNetTopic,
  )
where

import Circuit.Axioma.Test (Axiom, Verbosity (..), assert, checkAxiom)
import Circuit.Bimonoid (Bimonoid, Copy (..), CopyDiscard, Dagger (..), Discard (..), Merge (..), MergeZero, Zero (..), dagger)
import Circuit.Category (Category (..), (.>))
import Circuit.Net (Net, copyNet, discardNet, mergeNet, parNet, zeroNet)
import Circuit.Syntax (Layer (..), Syntax (..), bind, run)
import Circuit.Tensor (SemiTensor (..), Symmetric (..), Tensor)
import Circuit.Traced (Assoc (..))
import Control.Monad (when)
import Data.List (foldl')
import Prelude hiding (id, (.))

-- ---------------------------------------------------------------------------
-- the rows, as the library spells them
-- ---------------------------------------------------------------------------

-- | @SigCompose :+: SigPar :+: SigSwap :+: SigCopy :+: SigDiscard :+: SigMerge
-- :+: SigZero@ — a row is an 'Oper' at a fixed injection depth; the smart
-- constructors hide that depth.
copyRow :: (Copy (,) (->) a) => Net (,) (->) a (a, a)
copyRow = copyNet

discardRow :: (Discard (,) (->) a) => Net (,) (->) a ()
discardRow = discardNet

mergeRow :: Net (,) (->) (Integer, Integer) Integer
mergeRow = mergeNet

zeroRow :: Net (,) (->) () Integer
zeroRow = zeroNet

-- | Copy, keep one copy, discard the other: the composite the shard shape
-- leans on when it says a token belongs to exactly one shard.
keepLeft :: Net (,) (->) Integer Integer
keepLeft = copyRow .> parNet (Lift id) discardRow .> Lift fst

keepRight :: Net (,) (->) Integer Integer
keepRight = copyRow .> parNet discardRow (Lift id) .> Lift snd

-- ---------------------------------------------------------------------------
-- the three shapes
-- ---------------------------------------------------------------------------

leftShape :: [Integer] -> Integer
leftShape = foldl' (\acc x -> run mergeRow (acc, x)) 0

treeShape :: [Integer] -> Integer
treeShape = rounds
  where
    rounds [] = 0
    rounds [x] = x
    rounds xs = rounds (pairs xs)
    pairs (a : b : rest) = run mergeRow (a, b) : pairs rest
    pairs rest = rest

shardShape :: [Integer] -> Integer
shardShape xs =
  let (as, bs) = splitAt (length xs `div` 2) xs
      a = foldl' (\acc x -> run mergeRow (acc, x)) 0 as
      b = foldl' (\acc x -> run mergeRow (acc, x)) 0 bs
   in run mergeRow (a, b)

-- | The mutant: keep the left operand instead of adding. Same type, same
-- channel, different value — the shape of every counterexample in this library.
leftBiased :: [Integer] -> Integer
leftBiased = foldl' (\acc x -> if acc == 0 then x else acc) 0

-- ---------------------------------------------------------------------------
-- the rows
-- ---------------------------------------------------------------------------

corpus :: [Integer]
corpus = [1 .. 64]

shapesAgreeOk :: Bool
shapesAgreeOk = and [leftShape xs == treeShape xs | xs <- prefixes]
  where
    prefixes = [take n corpus | n <- [0 .. length corpus]]

shardAgreesOk :: Bool
shardAgreesOk = and [shardShape xs == leftShape xs | xs <- [corpus, take 7 corpus, [3], []]]

copyDiscardOk :: Bool
copyDiscardOk = and [run keepLeft x == x && run keepRight x == x | x <- corpus]

zeroOk :: Bool
zeroOk = run zeroRow () == 0 && leftShape [] == 0 && treeShape [] == 0

mutantDisagreesOk :: Bool
mutantDisagreesOk = leftBiased [1, 2, 3] /= treeShape [1, 2, 3] && leftBiased [1, 2, 3] == 1

-- | Regrouping the fan-in is the associativity half of the same claim.
regroupOk :: Bool
regroupOk = and [treeShape (a <> b <> c) == run mergeRow (run mergeRow (treeShape a, treeShape b), treeShape c) | (a, b, c) <- splits]
  where
    splits = [(take i corpus, take j (drop i corpus), drop (i + j) corpus) | i <- [0, 16, 32], j <- [16, 32, 48], i + j <= length corpus]

-- ---------------------------------------------------------------------------
-- wiring-level Net oracles
-- ---------------------------------------------------------------------------

-- | The structural instances produce the same free syntax the raw rows spell.
netCopyOk :: Bool
netCopyOk = run (copy :: Net (,) (->) Integer (Integer, Integer)) 5 == (5, 5)

netTensorOk :: Bool
netTensorOk =
  run (tensor (Lift (+ 1)) (Lift (* 2)) :: Net (,) (->) (Integer, Integer) (Integer, Integer)) (3, 4)
    == (4, 8)

netBraidOk :: Bool
netBraidOk =
  run (braid :: Net (,) (->) (Integer, Integer) (Integer, Integer)) (3, 4) == (4, 3)

-- | Fan-in pipeline from rows: split a value on two lanes, transform each
-- lane, then merge.
netFanInPipelineOk :: Bool
netFanInPipelineOk =
  run fanIn 5 == 16
  where
    fanIn :: Net (,) (->) Integer Integer
    fanIn = copy @(,) .> tensor (Lift (+ 1)) (Lift (* 2)) .> merge @(,)

-- | Equal fan-out/fan-in pipeline: copy, keep both lanes through a braid and
-- a parallel identity, and merge back.
netShardPipelineOk :: Bool
netShardPipelineOk =
  run shard 7 == 14
  where
    shard :: Net (,) (->) Integer Integer
    shard = copy @(,) .> tensor (Lift id) (Lift id) .> braid .> merge @(,)

-- | @bind unit@ on 'Net' typechecks once the target row has the structural
-- instances; the fold turns structural rows into 'Lift's, so it agrees by
-- value rather than syntactically.
netBindUnitOk :: Bool
netBindUnitOk =
  run (bind unit (copy :: Net (,) (->) Integer (Integer, Integer)) :: Net (,) (->) Integer (Integer, Integer)) 5
    == (5, 5)

-- * Bimonoid class laws, bundles, and dagger interlock

copyDiscardLawOk :: Bool
copyDiscardLawOk =
  and [fst (copy @(,) x) == x && snd (copy @(,) x) == x && discard @(,) x == () | x <- [0, 1, -3, 42] :: [Int]]
    && tensor id (copy @(,)) c == assoc (tensor (copy @(,)) id c)
    && braid (copy @(,) x) == copy @(,) x
  where
    x = 9 :: Int
    c = copy @(,) x

mergeZeroLawOk :: Bool
mergeZeroLawOk =
  and [mergeI (x, zeroI ()) == x && mergeI (zeroI (), x) == x | x <- [-3, 0, 7]]
    && mergeI (3, 4) == mergeI (4, 3)
    && mergeI (mergeI (1, 2), 3) == mergeI (1, mergeI (2, 3))
    && mergeI (1, mergeI (2, 3)) == 6
    && merge @(,) (True, False)
    && not (merge @(,) (False, False))
    && mergeL ([1, 2], [3, 4, 5]) == [4, 6, 5]
    && mergeL ([1, 2], [3]) == [4, 2]
    && mergeL ([], [3, 4]) == [3, 4]
    && zeroL () == []
    && mergeP ((3, 4), (5, 6)) == (8, 10)
    && zeroP () == (0, False)
  where
    mergeI :: (Int, Int) -> Int
    mergeI = merge @(,)
    zeroI :: () -> Int
    zeroI = zero @(,)
    mergeL :: ([Int], [Int]) -> [Int]
    mergeL = merge @(,)
    zeroL :: () -> [Int]
    zeroL = zero @(,)
    mergeP :: ((Int, Int), (Int, Int)) -> (Int, Int)
    mergeP = merge @(,)
    zeroP :: () -> (Int, Bool)
    zeroP = zero @(,)

copyCarriersOk :: Bool
copyCarriersOk =
  copy @(,) ((1, 2) :: (Int, Int)) == ((1, 2), (1, 2))
    && copy @(,) (Just (3 :: Int)) == (Just 3, Just 3)
    && copy @(,) ([1, 2] :: [Int]) == ([1, 2], [1, 2])
    && copy @(,) True == (True, True)
    && copy @(,) (() :: ()) == ((), ())
    && discard @(,) (Just 'x') == ()
    && discard @(,) ([1] :: [Int]) == ()

-- | Dagger interlock: forward copy is backward merge, forward discard is
-- backward zero, and the dual rules hold on both directions; dagger swaps
-- the directions and is involutive.
daggerInterlockOk :: Bool
daggerInterlockOk =
  front dcopy 5 == (5, 5)
    && back dcopy (2, 3) == 5
    && front ddiscard 5 == ()
    && back ddiscard () == 0
    && front dmerge (2, 3) == 5
    && back dmerge 5 == (5, 5)
    && front dzero () == 0
    && back dzero 0 == ()
    && front swapped (2, 3) == 5
    && back swapped 3 == (3, 3)
    && front (dagger (dagger dcopy)) 5 == (5, 5)
  where
    dcopy = copy @(,) @(Dagger (->)) @Int
    ddiscard = discard @(,) @(Dagger (->)) @Int
    dmerge = merge @(,) @(Dagger (->)) @Int
    dzero = zero @(,) @(Dagger (->)) @Int
    swapped = dagger dcopy

-- | The parameterised bundles are usable constraints: Bimonoid carries all
-- four methods, CopyDiscard the comonoid pair, MergeZero the monoid pair.
bimonoidBundleOk :: Bool
bimonoidBundleOk =
  viaBimonoid 5 == 10
    && copyDiscardWitness 5
    && mergeZeroWitness 5
  where
    viaBimonoid :: (Bimonoid (,) (->) Int) => Int -> Int
    viaBimonoid x = merge @(,) (copy @(,) x)
    copyDiscardWitness :: (CopyDiscard (,) (->) Int) => Int -> Bool
    copyDiscardWitness x = copy @(,) x == (x, x) && discard @(,) x == ()
    mergeZeroWitness :: (MergeZero (,) (->) Int) => Int -> Bool
    mergeZeroWitness x = merge @(,) (x, zero @(,) ()) == x && merge @(,) (zero @(,) (), x) == x

bimonoidNetAxioms :: [Axiom]
bimonoidNetAxioms =
  [ assert "left fold and balanced tree agree on every prefix of 1..64" shapesAgreeOk,
    assert "sharded fan-out agrees with the fold" shardAgreesOk,
    assert "copy then discard is the identity on either wire" copyDiscardOk,
    assert "zero is the empty sum for every shape" zeroOk,
    assert "negative control (named left-biased counterexample): the left-biased merge disagrees (the oracle has teeth)" mutantDisagreesOk,
    assert "regrouping the fan-in does not change the result" regroupOk,
    assert "Net Copy instance runs copy as a free wiring row" netCopyOk,
    assert "Net SemiTensor instance runs tensor on lanes" netTensorOk,
    assert "Net Symmetric instance runs braid on lanes" netBraidOk,
    assert "Net fan-in pipeline built from rows evaluates to the arithmetic result" netFanInPipelineOk,
    assert "Net shard pipeline built from rows evaluates to twice the input" netShardPipelineOk,
    assert "bind unit on Net typechecks with the structural instances and agrees by value" netBindUnitOk,
    assert "bimonoid Copy/Discard comonoid laws at (->) pairs and pairs of values" copyDiscardLawOk,
    assert "bimonoid Merge/Zero monoid laws across Int, Bool, list, and pair carriers" mergeZeroLawOk,
    assert "bimonoid Copy/Discard carrier instances for (), scalars, Bool, pairs, lists, Maybe" copyCarriersOk,
    assert "Dagger interlock dualises copy/discard/merge/zero and dagger is involutive" daggerInterlockOk,
    assert "CopyDiscard, MergeZero, and Bimonoid bundles are satisfiable and usable" bimonoidBundleOk
  ]

bimonoidNetTopic :: Verbosity -> IO [Bool]
bimonoidNetTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Bimonoid net oracles"
  mapM (checkAxiom verbosity) bimonoidNetAxioms
