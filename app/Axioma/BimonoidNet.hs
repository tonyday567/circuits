{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE TypeApplications #-}

-- | Bimonoid net oracles — the claim example 1 rests on, as a law.
--
-- Example 1 of the circuit-examples wave counts a corpus three ways and shows
-- the three transcripts agree. That is a fact about one corpus. This topic
-- states the law underneath it ⟜ the fan-in / fan-out shape of a bimonoid net
-- cannot change its result, because 'SigMerge' is commutative and associative
-- and 'SigCopy' with 'SigDiscard' is the identity.
--
-- The channel is 'Integer' under @(+)@, which the menu carries; the example's
-- keyed map is the example's complication, not the law's subject.
--
-- Mutation note ⟜ row 5 is the falsifier. A merge that keeps its left operand
-- (a left-biased union, the example's named counterexample) has the same channel
-- type but is not a commutative bimonoid and disagrees by value, so a green
-- suite here is a green suite that could have been red.
module Axioma.BimonoidNet
  ( bimonoidNetTopic,
  )
where

import Circuit.Axioma.Test (Axiom, Verbosity (..), assert, checkAxiom)
import Circuit.Bimonoid (Copy, CopyT (..), Dagger (..), Discard, DiscardT (..), MergeT (..), SigCopy (..), SigDiscard (..), SigMerge (..), SigZero (..), ZeroT (..))
import Circuit.Category (Category (..), (.>))
import Circuit.Net (Net, SigPar (..), daggerNet)
import Circuit.Syntax (Syntax (..), run, (:+:) (..))
import Circuit.Tensor (SemiTensor (..), Symmetric (..), Tensor, Unit, Unital (..))
import Circuit.Traced (Assoc (..))
import Control.Monad (when)
import Data.List (foldl')
import Prelude hiding (id, (.))

-- ---------------------------------------------------------------------------
-- the rows, as the library spells them
-- ---------------------------------------------------------------------------

-- | @SigCompose :+: SigPar :+: SigSwap :+: SigCopy :+: SigDiscard :+: SigMerge
-- :+: SigZero@ — a row is an 'Oper' at a fixed injection depth.
copyRow :: (Copy (->) a) => Net (,) (->) a (a, a)
copyRow = Oper (R (R (R (L SigCopy))))

discardRow :: (Discard (->) a) => Net (,) (->) a ()
discardRow = Oper (R (R (R (R (L SigDiscard)))))

mergeRow :: Net (,) (->) (Integer, Integer) Integer
mergeRow = Oper (R (R (R (R (R (L SigMerge))))))

zeroRow :: Net (,) (->) () Integer
zeroRow = Oper (R (R (R (R (R (R SigZero))))))

-- | Parallel composition on 'Net' is the 'SigPar' row; there is no
-- @Tensor (,) (Net …)@ instance to call.
parNet :: Net (,) (->) a b -> Net (,) (->) c d -> Net (,) (->) (a, c) (b, d)
parNet f g = Oper (R (L (SigPar f g)))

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
-- universal daggerNet witnesses
-- ---------------------------------------------------------------------------

-- | A phantom arrow carries only a row name. Its dictionaries are universal in
-- both tensor and object, so the polymorphic 'daggerNet' fold is checked without
-- depending on any concrete base semantics.
newtype Phantom a b = Phantom String
  deriving (Eq)

sameDagger :: Dagger Phantom a b -> Dagger Phantom a b -> Bool
sameDagger (Dagger (Phantom f) (Phantom b)) (Dagger (Phantom f') (Phantom b')) =
  f == f' && b == b'

instance Category Phantom where
  id = Phantom "id"
  Phantom f . Phantom g = Phantom (f <> " . " <> g)

instance Assoc w Phantom where
  assoc = Phantom "assoc"
  assoc' = Phantom "assoc'"

instance Unital w Phantom where
  unitl = Phantom "unitl"
  unitl' = Phantom "unitl'"
  unitr = Phantom "unitr"
  unitr' = Phantom "unitr'"

instance SemiTensor w Phantom where
  tensor (Phantom f) (Phantom g) = Phantom ("tensor " <> f <> " " <> g)

instance Tensor w Phantom

instance Symmetric w Phantom where
  braid = Phantom "braid"

instance CopyT w Phantom a where
  copyT = Phantom "copy"

instance DiscardT w Phantom a where
  discardT = Phantom "discard"

instance MergeT w Phantom a where
  mergeT = Phantom "merge"

instance ZeroT w Phantom a where
  zeroT = Phantom "zero"

universalCopyRow :: Net w (Dagger Phantom) a (w a a)
universalCopyRow = Oper (R (R (R (L SigCopy))))

universalDiscardRow :: Net w (Dagger Phantom) a (Unit w)
universalDiscardRow = Oper (R (R (R (R (L SigDiscard)))))

universalMergeRow :: Net w (Dagger Phantom) (w a a) a
universalMergeRow = Oper (R (R (R (R (R (L SigMerge))))))

universalZeroRow :: Net w (Dagger Phantom) (Unit w) a
universalZeroRow = Oper (R (R (R (R (R (R SigZero))))))

universalCopySwapOk :: Bool
universalCopySwapOk =
  sameDagger
    (run (daggerNet (universalCopyRow @(,) @Integer)))
    (Dagger (Phantom "merge") (Phantom "copy"))

universalCopyInvolutionOk :: Bool
universalCopyInvolutionOk =
  let n = universalCopyRow @(,) @Integer
   in sameDagger (run (daggerNet (daggerNet n))) (run n)

universalDiscardSwapOk :: Bool
universalDiscardSwapOk =
  sameDagger
    (run (daggerNet (universalDiscardRow @(,) @Integer)))
    (Dagger (Phantom "zero") (Phantom "discard"))

universalDiscardInvolutionOk :: Bool
universalDiscardInvolutionOk =
  let n = universalDiscardRow @(,) @Integer
   in sameDagger (run (daggerNet (daggerNet n))) (run n)

universalMergeSwapOk :: Bool
universalMergeSwapOk =
  sameDagger
    (run (daggerNet (universalMergeRow @(,) @Integer)))
    (Dagger (Phantom "copy") (Phantom "merge"))

universalMergeInvolutionOk :: Bool
universalMergeInvolutionOk =
  let n = universalMergeRow @(,) @Integer
   in sameDagger (run (daggerNet (daggerNet n))) (run n)

universalZeroSwapOk :: Bool
universalZeroSwapOk =
  sameDagger
    (run (daggerNet (universalZeroRow @(,) @Integer)))
    (Dagger (Phantom "discard") (Phantom "zero"))

universalZeroInvolutionOk :: Bool
universalZeroInvolutionOk =
  let n = universalZeroRow @(,) @Integer
   in sameDagger (run (daggerNet (daggerNet n))) (run n)

bimonoidNetAxioms :: [Axiom]
bimonoidNetAxioms =
  [ assert "left fold and balanced tree agree on every prefix of 1..64" shapesAgreeOk,
    assert "sharded fan-out agrees with the fold" shardAgreesOk,
    assert "copy then discard is the identity on either wire" copyDiscardOk,
    assert "zero is the empty sum for every shape" zeroOk,
    assert "negative control (named left-biased counterexample): the left-biased merge disagrees (the oracle has teeth)" mutantDisagreesOk,
    assert "regrouping the fan-in does not change the result" regroupOk,
    assert "daggerNet swaps universal copy and merge rows" universalCopySwapOk,
    assert "daggerNet is involutive on a universal copy row" universalCopyInvolutionOk,
    assert "daggerNet swaps universal discard and zero rows" universalDiscardSwapOk,
    assert "daggerNet is involutive on a universal discard row" universalDiscardInvolutionOk,
    assert "daggerNet swaps universal merge and copy rows" universalMergeSwapOk,
    assert "daggerNet is involutive on a universal merge row" universalMergeInvolutionOk,
    assert "daggerNet swaps universal zero and discard rows" universalZeroSwapOk,
    assert "daggerNet is involutive on a universal zero row" universalZeroInvolutionOk
  ]

bimonoidNetTopic :: Verbosity -> IO [Bool]
bimonoidNetTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Bimonoid net oracles"
  mapM (checkAxiom verbosity) bimonoidNetAxioms
