{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE QuantifiedConstraints #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-orphans -Wno-partial-fields #-}

-- | The free symmetric monoidal category with a bimonoid over a primitive set.
--
-- This module hosts the whole widen chain.  The symmetric-monoidal layer
-- (@SigPar@, @SigSwap@, the 'SMC' syntax and its 'daggerSMC') is
-- the layer on top of the generic free-construction substrate in
-- "Circuit.Syntax"; 'Net' extends it with structural rows for the bimonoid
-- operations: copy, discard, addition, and zero. 'FreeTrace' retains 'Lift'
-- arrows, sequential composition, and nested 'trace' syntax; it is not
-- normalised to one loop. 'Net' keeps the wiring inspectable — wiring you can
-- read backwards — whereas @Knot@ is the one-loop normal form over a
-- base-arrow body.
--
-- The bimonoid rows are the dagger's fixed structure: they live in
-- "Circuit.Bimonoid" alongside the @Dagger@ type. The dagger of a diamond
-- is the mirror image of the wiring, but 'Net' itself carries no dagger
-- mirror; 'Dagger' in "Circuit.Bimonoid" supplies the pair-swap along with
-- its bimonoid interlock instances.
--
-- @
-- Free = Lift + Compose
-- SMC  = Free + Par + Swap
-- Net  = SMC + Copy + Discard + Plus + Zero
-- @
--
-- 'Net' is a usable free syntax: the structural classes ('Unital', 'Assoc',
-- 'SemiTensor', 'Tensor', 'Symmetric', and the bimonoid 'CopyT' / 'DiscardT' /
-- 'MergeT' / 'ZeroT') have instances on @Net w arr@ lifted from the base
-- arrow @arr@, and the smart constructors ('copyNet', 'discardNet',
-- 'mergeNet', 'zeroNet', 'parNet', 'swapNet') spell the raw rows.
-- 'SMC' and 'FreeTrace' also carry 'Layer' instances; see 'Circuit.Syntax'
-- for the @bind unit@ caveat.
--
-- 'run' on a concrete @Net w arr@ term interprets it to a plain @arr@
-- arrow; @'evalInto' 'Lift'@ (or 'melt') reinterprets the structural rows
-- into the free traced syntax ('FreeTrace'; bimonoid rows become opaque
-- lifted arrows).
module Circuit.Net
  ( -- * Net
    Net,

    -- * Smart constructors
    copyNet,
    discardNet,
    mergeNet,
    zeroNet,
    parNet,
    swapNet,

    -- * Conversion
    widen,
    melt,

    -- * Symmetric-monoidal layer
    SMC,

    -- ** Dagger mirror
    daggerSMC,

    -- ** Signatures (exported for other syntax layers)
    SigPar (..),
    SigSwap (..),
  )
where

import Circuit.Bimonoid
  ( CopyT (..),
    Dagger (..),
    DiscardT (..),
    MergeT (..),
    SigCopy (..),
    SigDiscard (..),
    SigMerge (..),
    SigZero (..),
    ZeroT (..),
    dagger,
  )
import Circuit.Category (Category (..))
import Circuit.Syntax
  ( Algebra (..),
    Layer (..),
    SigCompose (..),
    Syntax (..),
    eval,
    evalInto,
    (:+:) (..),
  )
import Circuit.Tensor (SemiTensor (..), Symmetric (..), Tensor, Unit, Unital (..))
import Circuit.Tensor qualified as T
import Circuit.Trace (FreeTrace)
import Circuit.Traced (Assoc (..), OuterSwap (..), Strength (..), Trace (..))
import Data.Kind (Type)
import Prelude hiding (id, (.))

-- $setup
-- >>> import Circuit.Bimonoid (Dagger (..), dagger)
-- >>> import Circuit.Net
-- >>> import Circuit.Trace (FreeTrace)
-- >>> import Circuit.Syntax (Syntax (Lift), bind, eval, evalInto, run)
-- >>> import Circuit.Category ((.), (.>))
-- >>> import Prelude hiding (id, (.))

-- * Symmetric-monoidal layer

-- | This layer packages the symmetric-monoidal structure on top of the
-- generic free-construction substrate in "Circuit.Syntax". The signature
-- sum is
--
-- @
-- @SigCompose@ ':+:' @SigPar@ w ':+:' @SigSwap@ w
-- @
--
-- where @SigCompose@ provides sequential composition, @SigPar@ w provides
-- parallel composition over the wiring tensor @w@, and @SigSwap@ w provides
-- the symmetry / braiding.
--
-- The 'Tensor' and 'Symmetric' instances are the syntactic constructors:
-- @'Tensor.tensor' f g@ builds a @SigPar@ node and @'Symmetric.braid'@ builds
-- a @SigSwap@ node. Folding uses 'Circuit.Syntax.eval' or
-- 'Circuit.Syntax.evalInto'.

-- ** Signatures

-- | Parallel composition over the wiring tensor @w@.
data SigPar (w :: Type -> Type -> Type) arr rec a b where
  SigPar ::
    rec a b ->
    rec c d ->
    SigPar w arr rec (w a c) (w b d)

instance (Tensor w arr') => Algebra (SigPar w) arr arr' where
  type Ctx (SigPar w) arr arr' = Tensor w arr'
  alg _ rec (SigPar f g) = T.tensor (rec f) (rec g)

-- | Symmetric braiding over the wiring tensor @w@.
data SigSwap (w :: Type -> Type -> Type) arr rec a b where
  SigSwap :: SigSwap w arr rec (w a b) (w b a)

instance (Symmetric w arr') => Algebra (SigSwap w) arr arr' where
  type Ctx (SigSwap w) arr arr' = Symmetric w arr'
  alg _ _ SigSwap = T.braid

-- ** Free symmetric monoidal category

-- | Free symmetric monoidal category over wiring tensor @w@.
type SMC w arr = Syntax (SigCompose :+: SigPar w :+: SigSwap w) arr

-- | Include an 'SMC' circuit into 'Net'.
--
-- Naming caveat: @widen@ widens the signature sum from 'SMC' rows to 'Net'
-- rows; the name is kept for 0.3.0.0.
--
-- The injection recurses through the SMC signature sum and rebuilds each node
-- in the larger 'Net' signature sum.  Composing with @'evalInto' 'Lift'@ in
-- the other direction — projecting the bimonoid rows back to lifted arrows —
-- gives the adjunction between 'SMC' and 'Net'.
--
-- >>> let m = Lift (+1) . Lift (*2) :: SMC (,) (->) Int Int
-- >>> run (widen m :: Net (,) (->) Int Int) 5
-- 11
--
-- Coherence: 'evalInto' 'Lift' projects 'widen' back to the original 'SMC'.
--
-- >>> eval (evalInto Lift (widen m :: Net (,) (->) Int Int) :: SMC (,) (->) Int Int) 5
-- 11
-- >>> eval m 5
-- 11
--
-- Coherence: 'Net' folds through 'widen' match 'SMC' folds.
--
-- >>> let h f = f
-- >>> (bind h (widen m :: Net (,) (->) Int Int) :: Int -> Int) 5
-- 11
-- >>> (evalInto h m :: Int -> Int) 5
-- 11
--
-- Coherence: mirroring commutes with 'widen'.
--
-- >>> let dm = Lift (Dagger (+1) (subtract 1)) . Lift (Dagger (*2) (\x -> x `div` 2)) :: SMC (,) (Dagger (->)) Int Int
-- >>> front (dagger (eval dm)) 10
-- 4
-- >>> front (dagger (run (widen dm :: Net (,) (Dagger (->)) Int Int))) 10
-- 4
-- >>> front (run (widen (daggerSMC dm) :: Net (,) (Dagger (->)) Int Int)) 10
-- 4
widen :: SMC w arr a b -> Net w arr a b
widen (Lift f) = Lift f
widen (Oper op) = case op of
  L (SigCompose g f) -> Oper (L (SigCompose (widen g) (widen f)))
  R (L (SigPar f g)) -> Oper (R (L (SigPar (widen f) (widen g))))
  R (R SigSwap) -> Oper (R (R (L SigSwap)))

-- | Mirror an 'SMC' built over @Dagger@.
--
-- Reverses composition, daggers each Lifted arrow, and leaves 'Circuit.Tensor.tensor'
-- and 'Circuit.Tensor.braid' self-dual. This is the constraint-free structural
-- dagger of the SMC layer: it works with ordinary lifted @Dagger (->)@ arrows.
-- For an 'SMC' term, `widen . daggerSMC` mirrors it inside 'Net'; for a
-- 'Dagger' arrow evaluated out of an SMC or Net term, 'Circuit.Bimonoid.dagger'
-- swaps the forward and backward directions.
daggerSMC ::
  forall w arr a b.
  SMC w (Dagger arr) a b ->
  SMC w (Dagger arr) b a
daggerSMC (Lift d) = Lift (dagger d)
daggerSMC (Oper op) = case op of
  L (SigCompose g f) -> Oper (L (SigCompose (daggerSMC f) (daggerSMC g)))
  R (L (SigPar f g)) -> Oper (R (L (SigPar (daggerSMC f) (daggerSMC g))))
  R (R SigSwap) -> Oper (R (R SigSwap))

-- ** Instances for the free symmetric monoidal category

instance (Category arr) => Category (SMC w arr) where
  id = Lift id
  f . g = Oper (L (SigCompose f g))

instance (Unital w arr) => Unital w (SMC w arr) where
  unitl = Lift T.unitl
  unitl' = Lift T.unitl'
  unitr = Lift T.unitr
  unitr' = Lift T.unitr'

instance (SemiTensor w arr) => SemiTensor w (SMC w arr) where
  tensor f g = Oper (R (L (SigPar f g)))

-- | 'Tensor' for 'SMC' is the conjunction: the 'Unital' lift above plus
-- this 'SemiTensor' lift.
instance (Tensor w arr) => Tensor w (SMC w arr)

instance (Symmetric w arr) => Symmetric w (SMC w arr) where
  braid = Oper (R (R SigSwap))

instance (Category arr, Assoc t arr) => Assoc t (SMC w arr) where
  assoc = Lift assoc
  assoc' = Lift assoc'

instance (Category arr, OuterSwap t arr) => OuterSwap t (SMC w arr) where
  outerSwap = Lift outerSwap

instance (Strength t arr, Symmetric w arr) => Strength t (SMC w arr) where
  strength f = Lift (strength (eval f))

-- | Trace in the base arrow. Iteration as a loop with joined wires needs no
-- new syntax: the codiagonal is @trace (either g g) = trace (g . mergeT)@.
--
-- The codiagonal joins an iteration's entry and feedback wires.
-- The @SigMerge@ node 'Net' already supplies the join, and the
-- 'Circuit.Trace.SigTrace' node supplies the loop. The body melts Net to a
-- function through the 'Circuit.Bimonoid.MergeT' Either dictionary, lifts
-- into 'FreeTrace', and folds through 'Trace' Either:
--
-- >>> import Circuit.Bimonoid (SigMerge (..))
-- >>> import Circuit.Syntax (Syntax (..), (:+:) (..))
-- >>> import Circuit.Traced (trace)
-- >>> let down n = if n <= (0 :: Int) then Right n else Left (n - 1)
-- >>> let body = Lift down . Oper (R (R (R (R (R (L SigMerge)))))) :: Net Either (->) (Either Int Int) (Either Int Int)
-- >>> eval (trace (Lift (run body)) :: FreeTrace Either (->) Int Int) 5
-- 0
-- >>> trace (either down down) 5
-- 0
instance (Trace t arr, Symmetric w arr) => Trace t (SMC w arr) where
  trace body = Lift (trace (eval body))

-- * Net

-- | The free symmetric monoidal category with a bimonoid.
--
-- 'Net' is the free 'Syntax' over the signature sum
--
-- @
-- @SigCompose@ ':+:' @SigPar@ w ':+:' @SigSwap@ w ':+:' @SigCopy@ w ':+:' @SigDiscard@ w ':+:' @SigMerge@ w ':+:' @SigZero@ w
-- @
--
-- The 'Lift' constructor embeds a base arrow; the 'Oper' constructor holds
-- one of the signature nodes.  'widen' embeds an entire 'SMC' circuit.
type Net (w :: Type -> Type -> Type) arr =
  Syntax (SigCompose :+: SigPar w :+: SigSwap w :+: SigCopy w :+: SigDiscard w :+: SigMerge w :+: SigZero w) arr

-- | The 'Category' instance is the generic free-category instance:
-- 'id' is a lifted identity and composition is a @SigCompose@ node.
instance (Category arr) => Category (Net w arr) where
  id = Lift id
  f . g = Oper (L (SigCompose f g))

-- | Copy row: the contraction half of the comonoid.
copyNet :: (CopyT w arr a) => Net w arr a (w a a)
copyNet = Oper (R (R (R (L SigCopy))))
{-# INLINE copyNet #-}

-- | Discard row: the weakening half of the comonoid.
discardNet :: (DiscardT w arr a) => Net w arr a (Unit w)
discardNet = Oper (R (R (R (R (L SigDiscard)))))
{-# INLINE discardNet #-}

-- | Merge row: the multiplication half of the monoid.
mergeNet :: (MergeT w arr a) => Net w arr (w a a) a
mergeNet = Oper (R (R (R (R (R (L SigMerge))))))
{-# INLINE mergeNet #-}

-- | Zero row: the unit half of the monoid.
zeroNet :: (ZeroT w arr a) => Net w arr (Unit w) a
zeroNet = Oper (R (R (R (R (R (R SigZero))))))
{-# INLINE zeroNet #-}

-- | Parallel composition row.
parNet :: Net w arr a b -> Net w arr c d -> Net w arr (w a c) (w b d)
parNet f g = Oper (R (L (SigPar f g)))
{-# INLINE parNet #-}

-- | Symmetry row.
swapNet :: Net w arr (w a b) (w b a)
swapNet = Oper (R (R (L SigSwap)))
{-# INLINE swapNet #-}

-- ** Structural instances

-- | 'Unital' for 'Net' is the lifted base unitors.
instance (Category arr, Unital w arr) => Unital w (Net w arr) where
  unitl = Lift unitl
  {-# INLINE unitl #-}
  unitl' = Lift unitl'
  {-# INLINE unitl' #-}
  unitr = Lift unitr
  {-# INLINE unitr #-}
  unitr' = Lift unitr'
  {-# INLINE unitr' #-}

-- | 'Assoc' for 'Net' is the lifted base associator.
instance (Category arr, Assoc w arr) => Assoc w (Net w arr) where
  assoc = Lift assoc
  {-# INLINE assoc #-}
  assoc' = Lift assoc'
  {-# INLINE assoc' #-}

-- | 'SemiTensor' for 'Net' builds a 'SigPar' node.
instance (Category arr, Assoc w arr) => SemiTensor w (Net w arr) where
  tensor f g = Oper (R (L (SigPar f g)))
  {-# INLINE tensor #-}

-- | 'Tensor' for 'Net' combines the lifted unitors and 'SigPar'.
instance (Category arr, Tensor w arr) => Tensor w (Net w arr)

-- | 'Symmetric' for 'Net' builds a 'SigSwap' node.
instance (Category arr, Tensor w arr) => Symmetric w (Net w arr) where
  braid = Oper (R (R (L SigSwap)))
  {-# INLINE braid #-}

-- | 'CopyT' for 'Net' builds a 'SigCopy' node from the base dictionary.
instance (CopyT w arr a) => CopyT w (Net w arr) a where
  copyT = Oper (R (R (R (L SigCopy))))
  {-# INLINE copyT #-}

-- | 'DiscardT' for 'Net' builds a 'SigDiscard' node from the base dictionary.
instance (DiscardT w arr a) => DiscardT w (Net w arr) a where
  discardT = Oper (R (R (R (R (L SigDiscard)))))
  {-# INLINE discardT #-}

-- | 'MergeT' for 'Net' builds a 'SigMerge' node from the base dictionary.
instance (MergeT w arr a) => MergeT w (Net w arr) a where
  mergeT = Oper (R (R (R (R (R (L SigMerge))))))
  {-# INLINE mergeT #-}

-- | 'ZeroT' for 'Net' builds a 'SigZero' node from the base dictionary.
instance (ZeroT w arr a) => ZeroT w (Net w arr) a where
  zeroT = Oper (R (R (R (R (R (R SigZero))))))
  {-# INLINE zeroT #-}

-- ** Layer instance

-- | 'SMC' is a 'Layer': the target must be 'Symmetric' in @w@, no extra
-- source constraints are needed, and 'bind' is 'evalInto'.
--
-- The @bind unit = id@ law holds only up to structural unfolding: the target
-- row unfolds 'SigPar' and 'SigSwap' into 'Circuit.Tensor.tensor' and
-- 'Circuit.Tensor.braid', while the source keeps the syntax nodes.
instance Layer (Syntax (SigCompose :+: SigPar w :+: SigSwap w)) where
  type Law (Syntax (SigCompose :+: SigPar w :+: SigSwap w)) arr' = Symmetric w arr'
  type Bind (Syntax (SigCompose :+: SigPar w :+: SigSwap w)) arr = ()
  unit = Lift
  bind = evalInto

-- * Interpretation

-- | Melt the structural rows of a 'Net' into the free traced syntax.
--
-- Naming caveat: @melt@ is the structural-row projection from 'Net' to
-- 'FreeTrace'; the evocative name hides that it is a change of syntax layer
-- rather than an evaluation. The name is kept for 0.3.0.0.
--
-- The interpretation from the free symmetric monoidal category with a
-- bimonoid to the free traced monoidal category, at one tensor: structural
-- rows (@SigPar@, @SigCopy@, @SigMerge@, etc.) become opaque base-arrow
-- operations wrapped in 'Lift'; @SigCompose@ uses the 'Category' instance
-- of 'FreeTrace'. Totality is free — 'Net' has no feedback constructor, so
-- the domain is a finite wiring tree and 'evalInto' is structural.
--
-- The 'Trace' constraint on @melt@ comes from the 'FreeTrace' evaluation
-- context (its 'Algebra' for @SigTrace@ requires 'Trace' even when the
-- term contains no feedback); the projection itself is feedback-free.
--
-- The agreement: for a concrete @n :: Net w arr a b@,
-- @'run' n == 'eval' ('melt' n)@ — folding a net straight to the base
-- arrow agrees with melting to 'FreeTrace' and evaluating there.
--
-- >>> import Circuit.Bimonoid (SigCopy (..))
-- >>> import Circuit.Syntax (Syntax (..), (:+:) (..))
-- >>> let copyNet = Lift (+1) .> Oper (R (R (R (L SigCopy)))) :: Net (,) (->) Int (Int, Int)
-- >>> eval (melt copyNet :: FreeTrace (,) (->) Int (Int, Int)) 5
-- (6,6)
--
-- On the Either iteration example above, melting commutes with the fold:
--
-- >>> import Circuit.Bimonoid (SigMerge (..))
-- >>> let down n = if n <= (0 :: Int) then Right n else Left (n - 1)
-- >>> let body = Lift down . Oper (R (R (R (R (R (L SigMerge)))))) :: Net Either (->) (Either Int Int) (Either Int Int)
-- >>> run body (Right 5)
-- Left 4
-- >>> eval (melt body) (Right 5)
-- Left 4
--
-- The cross-tensor spelling @Net w arr -> FreeTrace t arr@ is deliberately
-- not restored: the through-'Trace' 'Assoc' instance forces @w ~ t@.
melt ::
  (Symmetric w arr, Trace w arr) =>
  Net w arr a b ->
  FreeTrace w arr a b
melt = evalInto Lift

-- | Free symmetric monoidal category with a bimonoid.
--
-- Structural rows are interpreted in the target category: parallel
-- composition uses 'Circuit.Tensor.tensor', braiding uses
-- 'Circuit.Tensor.braid', and the bimonoid
-- generators are the images under @h@ of the source dictionaries carried
-- by the @SigCopy@, @SigDiscard@, @SigMerge@, and @SigZero@ constructors.
--
-- [Conditional] 'bind' @h@ interprets bimonoid generators as images under
-- @h@ of the source arrow's dictionaries.  This is the free-PROP fold
-- only when @h@ is a bimonoid homomorphism (automatic for the generator
-- embedding, but must be verified for custom @h@).
instance Layer (Syntax (SigCompose :+: SigPar w :+: SigSwap w :+: SigCopy w :+: SigDiscard w :+: SigMerge w :+: SigZero w)) where
  type Law (Syntax (SigCompose :+: SigPar w :+: SigSwap w :+: SigCopy w :+: SigDiscard w :+: SigMerge w :+: SigZero w)) arr' = Symmetric w arr'
  type Bind (Syntax (SigCompose :+: SigPar w :+: SigSwap w :+: SigCopy w :+: SigDiscard w :+: SigMerge w :+: SigZero w)) arr = ()
  unit = Lift
  bind ::
    forall arr' arr a b.
    (Law (Syntax (SigCompose :+: SigPar w :+: SigSwap w :+: SigCopy w :+: SigDiscard w :+: SigMerge w :+: SigZero w)) arr') =>
    (forall x y. arr x y -> arr' x y) ->
    Syntax (SigCompose :+: SigPar w :+: SigSwap w :+: SigCopy w :+: SigDiscard w :+: SigMerge w :+: SigZero w) arr a b ->
    arr' a b
  bind = evalInto
