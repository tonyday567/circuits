{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE TypeApplications #-}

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
import Circuit.Bimonoid (Copy, CopyT (..), Discard, DiscardT (..), copy, merge)
import Circuit.Category (Category (..), (.>))
import Circuit.Net (Net, copyNet, discardNet, mergeNet, parNet, zeroNet)
import Circuit.Syntax (Layer (..), Syntax (..), bind, run)
import Circuit.Tensor (SemiTensor (..), Symmetric (..), Tensor)
import Control.Monad (when)
import Data.List (foldl')
import Prelude hiding (id, (.))

-- ---------------------------------------------------------------------------
-- the rows, as the library spells them
-- ---------------------------------------------------------------------------

-- | @SigCompose :+: SigPar :+: SigSwap :+: SigCopy :+: SigDiscard :+: SigMerge
-- :+: SigZero@ — a row is an 'Oper' at a fixed injection depth; the smart
-- constructors hide that depth.
copyRow :: (Copy (->) a) => Net (,) (->) a (a, a)
copyRow = copyNet

discardRow :: (Discard (->) a) => Net (,) (->) a ()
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
    fanIn = copy .> tensor (Lift (+ 1)) (Lift (* 2)) .> merge

-- | Equal fan-out/fan-in pipeline: copy, keep both lanes through a braid and
-- a parallel identity, and merge back.
netShardPipelineOk :: Bool
netShardPipelineOk =
  run shard 7 == 14
  where
    shard :: Net (,) (->) Integer Integer
    shard = copy .> tensor (Lift id) (Lift id) .> braid .> merge

-- | @bind unit@ on 'Net' typechecks once the target row has the structural
-- instances; the fold turns structural rows into 'Lift's, so it agrees by
-- value rather than syntactically.
netBindUnitOk :: Bool
netBindUnitOk =
  run ((bind unit (copy :: Net (,) (->) Integer (Integer, Integer))) :: Net (,) (->) Integer (Integer, Integer)) 5
    == (5, 5)

bimonoidNetAxioms :: [Axiom]
bimonoidNetAxioms =
  [ assert "left fold and balanced tree agree on every prefix of 1..64" shapesAgreeOk,
    assert "sharded fan-out agrees with the fold" shardAgreesOk,
    assert "copy then discard is the identity on either wire" copyDiscardOk,
    assert "zero is the empty sum for every shape" zeroOk,
    assert "negative control (named left-biased counterexample): the left-biased merge disagrees (the oracle has teeth)" mutantDisagreesOk,
    assert "regrouping the fan-in does not change the result" regroupOk,
    assert "Net CopyT instance runs copy as a free wiring row" netCopyOk,
    assert "Net SemiTensor instance runs tensor on lanes" netTensorOk,
    assert "Net Symmetric instance runs braid on lanes" netBraidOk,
    assert "Net fan-in pipeline built from rows evaluates to the arithmetic result" netFanInPipelineOk,
    assert "Net shard pipeline built from rows evaluates to twice the input" netShardPipelineOk,
    assert "bind unit on Net typechecks with the structural instances and agrees by value" netBindUnitOk
  ]

bimonoidNetTopic :: Verbosity -> IO [Bool]
bimonoidNetTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Bimonoid net oracles"
  mapM (checkAxiom verbosity) bimonoidNetAxioms
