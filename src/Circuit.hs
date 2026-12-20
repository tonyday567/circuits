{-# LANGUAGE DuplicateRecordFields #-}

-- | Circuit: channels, open two-lane morphisms, and their runners.
--
-- == Tutorial
--
-- This module re-exports the public API, grouped into sections. A circuit
-- here is not necessarily boolean and need not be a value of a type named
-- @Circuit@: @circuits@ is the collective term for open morphisms, their
-- interfaces and channels, static wiring, and runners.
--
-- === Channels: open two-lane morphisms
--
-- A /channel/ is the open two-lane body
--
-- > arr (t ch i) (t' ch' o)
--
-- where one lane carries the pre/post channel @ch@\/@ch'@ and the other
-- carries the input/output interface @i@\/@o@. The body is open: seeding,
-- observation, closure, feedback, and tape iteration belong to packagings
-- and runners rather than being intrinsic to it.
--
-- The representations name what they preserve. 'Channel' is the separated
-- form with independent 'commit' and 'emit' legs. 'Step' is the fused form
-- of the same body: one arrow @arr (t ch i) (t' ch' o)@. 'Mealy' is the
-- fused 'Step' machine alias; 'Moore' is the recurrent separated alias
-- @Channel t (,) ch ch ch () arr i o@; 'Poles' is the memoryless
-- @(Const, Const)@ 'Channel' alias. 'Body' is the diagonal open-transition
-- alias; 'Lens' is its off-diagonal alias and hosts the function-corner
-- 'lens' / 'uniformLens' / 'applyLens' / 'composeLens' helpers. 'Knot'
-- hides the feedback channel existentially; "Circuit.Net" and
-- "Circuit.Trace" keep static wiring inspectable ('Net', 'FreeTrace');
-- "Circuit.Hyper" is the final continuation encoding.
--
-- Fused and separated channels share the two-lane body and its structural
-- wiring; the separated form additionally exposes its legs for independent
-- use. Hiding changes capabilities: once 'Knot' has hidden a channel, an
-- external runner cannot seed or observe that channel directly. 'stepAsKnot'
-- converts a diagonal 'Step' to a 'Knot' losslessly at the body level; there
-- is no general inverse.
--
-- Runners supply different semantics for the same body: 'scan' and 'fold'
-- iterate an exposed 'Moore' channel over a 'Foldable' tape ('scanM' and
-- 'foldM' are list specialisations; 'scanM_' drops the initial observation),
-- while 'Circuit.Traced.trace' closes a hidden channel as feedback. Neither
-- is the universal runner. One window body gives different answers under
-- 'scanM' and 'trace' in the Machines section below. The interface
-- vocabulary lives in "Circuit.Uniform"; the Moore/Mealy universal-pairing
-- programme is optional context, not a prerequisite.
--
-- The State/Store/internal-hom currying and 'Pro' presentations are secondary
-- views of this body; "Circuit.Channel" presents them after the channel
-- story.
--
-- === Arrows: what circuits are made of
--
-- "Circuit.Category" is the local category hierarchy: composition, poles
-- for products and coproducts, no object constraints. "Circuit.Tensor" is
-- the tensor action and braiding. "Circuit.Traced" chooses the feedback
-- discipline: lazy knots over @(,)@, terminating iteration over `Either`,
-- scheduling over `Data.These.These`. "Circuit.Bimonoid" is the bimonoid
-- layer of circuit wiring, copy and discard. Finite relations — the
-- reference semantics in two grades — live in the sibling package
-- @circuits-rel@ as "Circuit.Rel".
--
-- The counter at this level is a bare function, an update paired with an
-- observation:
--
-- >>> let counter (n, i) = (n + i, n)
-- >>> counter (0, 1)
-- (1,0)
--
-- Over the @(,)@ tensor the feedback value and the output are produced
-- simultaneously, which ties a lazy knot:
--
-- >>> let powers (ns, ()) = (1 : map (*2) ns, take 5 ns)
-- >>> trace powers () :: [Integer]
-- [1,2,4,8,16]
--
-- Over `Either` the loop ends when the body answers `Right`:
--
-- >>> let step n = if n < 5 then Left (n + 1) else Right n
-- >>> trace (either step step) (0 :: Int)
-- 5
--
-- === Syntax: free constructions
--
-- "Circuit.Syntax" is the generic substrate: signatures, free layers,
-- folds (@run@, @eval@, @bind@) and injections (@unit@, `Lift`).
-- "Circuit.Trace" adds feedback to the free syntax, making it traced.
-- "Circuit.Net" packages the free symmetric monoidal category with a
-- bimonoid over a primitive set. 'Step' — from "Circuit.Channel" — is
-- the knot-body arrow @arr (t ch a) (t' ch' b)@, the stateful tick the
-- machine and traced lanes share. "Circuit.Hyper" is the final,
-- coinductive encoding.
--
-- As a single step, the counter is one morphism @(Int, Int) -> (Int, Int)@,
-- run through its own arrow:
--
-- >>> let counterStep = Step (\(n, i) -> (n + i, n)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case counterStep of Step f -> f (0, 1)
-- (1,0)
--
-- The same wiring can be written in free syntax and run. `widen` embeds
-- the primitive layer into the net; `run` folds the net back down:
--
-- >>> let m = Lift (*2) .> Lift (+1) :: SMC (,) (->) Int Int
-- >>> run (widen m :: Net (,) (->) Int Int) 5
-- 11
--
-- @FreeTrace@ is the inspectable free-syntax form; @Hyper@ is the final
-- encoding. Convert with `encode`, observe with `observe`:
--
-- >>> observe (encode (Lift (+1) :: FreeTrace (,) (->) Int Int)) 41
-- 42
--
-- === Machines: stateful observations
--
-- "Circuit.Channel" is the coherent channel account: 'Channel' is the separated
-- representation (independent 'commit' and 'emit' legs), 'Step' is the fused
-- representation, 'Mealy' is the fused 'Step' alias, 'Moore' is the recurrent
-- separated alias, 'Poles' is the memoryless @(Const, Const)@ alias, 'Body' is
-- the diagonal open-transition alias, and 'Lens' is the off-diagonal alias
-- hosting the function-corner lens helpers. The seeded 'scan' and 'fold'
-- runners iterate an exposed 'Moore' channel over 'Foldable' input, with
-- 'scanM' and 'foldM' as list specialisations and 'scanM_' as the
-- post-commit-only list runner.
--
-- The counter as a Moore machine — commit adds the input to the channel and
-- emit reads it. The supplied seed is observed before input; every later
-- observation follows an ordinary commit:
--
-- >>> let counter = Channel (\(n, i) -> n + i) (\n -> ((), n)) :: Moore (,) Int (->) Int Int
-- >>> scanM 0 counter [1,1,1]
-- [0,1,2,3]
--
-- A one-shot post-step observation is one 'commit' followed by 'emit':
--
-- >>> case counter of Channel c e -> snd (e (c (0, 1)))
-- 1
--
-- A fold observes only the final fresh channel:
--
-- >>> foldM 0 counter [1,1,1]
-- 3
--
-- A Moore machine can be hung on an interface — 'Uniform' names one
-- direction set at every position, and 'Moore' takes the directions and
-- positions directly, here @Int@ in and @Int@ out:
--
-- >>> let mac = Channel (\(n, d) -> n + d) (\n -> ((), n)) :: Moore (,) Int (->) Int Int
-- >>> case mac of Channel c e -> snd (e (c (0, 1)))
-- 1
--
-- One window body gives different answers under a seeded tape runner and a
-- traced knot. 'scanM' emits the initial channel then each fresh channel;
-- 'trace' supplies no tape and ties the channel as a lazy feedback loop:
--
-- >>> let win (ns, i) = (i : ns, take 3 (i : ns))
-- >>> let window = Channel (\(ns, i) -> i : ns) (\ns -> ((), take 3 ns)) :: Moore (,) [Int] (->) Int [Int]
-- >>> scanM [] window [1,2,3,4]
-- [[],[1],[2,1],[3,2,1],[4,3,2]]
-- >>> trace win 7
-- [7,7,7]
--
-- === Representations and conversion loss
--
-- Start with the channel boundary. 'Channel' is the separated form with
-- independent 'commit' and 'emit' legs; it does not impose an order between
-- them. 'Step' is the fused form of the same two-lane body. A 'Body'
-- identifies the post-input and pre-output positions, so 'bodyAsStep' can
-- compose those legs. Fused and separated channels share the body and
-- structural wiring; separated additionally exposes legs. Initial
-- computation belongs upstream of the recurrent body; a seeded runner
-- supplies an explicit channel to the first ordinary commit. 'Step' itself
-- carries neither initialisation nor a runner.
--
-- Two kinds of loss then stay distinct:
--
-- * 'Knot' /hides/ a channel existentially. The value and its runtime role
--   remain, but its type is no longer nameable at the sealed interface, and
--   an external runner can no longer seed or observe it directly.
-- * 'melt' makes wiring /opaque/: structural rows become base arrows wrapped
--   in 'Lift'. Their interpretation remains, but the rows cannot be inspected
--   as rows in the result.
-- * @run@ and @bind@ on 'Knot' /compute feedback away/ with 'trace'. This
--   closes the hidden channel; it does not iterate a machine over an input
--   tape. The runners in "Circuit.Channel" supply different semantics.
--
-- The representations in "Circuit.Net", "Circuit.Trace", "Circuit.Hyper", and
-- "Circuit.Channel" make different trade-offs:
--
-- * 'Net' keeps symmetric-monoidal and bimonoid wiring inspectable: parallel,
--   swap, copy, discard, merge, and zero rows are syntax. It has no feedback
--   constructor.
-- * 'FreeTrace' keeps 'Lift', sequential composition, and 'SigTrace' as an
--   inspectable free-syntax tree. It is not the one-loop normal form.
-- * 'Knot' is either 'Arr' or one 'Knot' over a base-arrow body, with an
--   existential feedback channel. Use it for the one-knot normal form; its
--   elimination calls 'trace' and supplies neither a tape nor a seed.
-- * 'Hyper' and 'HyperA' are final continuation encodings. They support
--   composition and observation through the dual rather than inspection of
--   the original syntax or a named feedback channel.
-- * 'Step' is one fused tick @arr (t ch i) (t' ch' o)@, with visible channel
--   types. Use it when the tick is the whole artifact. 'Body' and 'Moore'
--   keep their leg boundaries visible instead.
--
-- The existing conversions preserve and discard different information:
--
-- * 'widen' in "Circuit.Net" embeds @SMC w arr a b@ as @Net w arr a b@. It
--   preserves every SMC constructor, base arrow, tensor, and interface, and
--   discards nothing.
-- * 'melt' in "Circuit.Net" maps @Net w arr a b@ to @FreeTrace w arr a b@. It
--   preserves the interface, tensor, base arrow, sequential syntax, and
--   denotation; the owning module states @run \@Net = eval . melt@. It
--   discards inspectable 'SigPar', 'SigSwap', 'SigCopy', 'SigDiscard',
--   'SigMerge', and 'SigZero' rows, including access to their wiring and
--   generator dictionaries, by interpreting them as opaque 'Lift' arrows.
-- * 'encode' and 'encodeK' in "Circuit.Hyper" preserve composition, trace,
--   interface, and observation. The owning module documents
--   @observe . encode = eval@. They discard the 'Lift', 'SigCompose', and
--   'SigTrace' syntax tree: the result is final continuation structure, not
--   inspectable initial syntax.
-- * 'observe' and 'observeK' in "Circuit.Hyper" preserve external function or
--   Kleisli behaviour. They discard the continuation representation and its
--   intensional account of feedback.
-- * 'bodyAsStep' in "Circuit.Channel" composes @emit . commit@ to produce a 'Step'.
--   It preserves the exact fused one-tick arrow, channel types, and
--   post-commit output discipline. It discards the separate commit and emit
--   leg boundaries; initialisation remains outside this fusion.
-- * 'stepAsKnot' in "Circuit.Channel" hides the diagonal channel of a fused
--   'Step' as a 'Knot' without altering the underlying arrow. It is total
--   and lossless at the body level; there is no general inverse because the
--   hidden channel type is not recoverable.
-- * @run@ and @bind@ on 'Knot' return an 'Arr' body or map a 'Knot' body and
--   apply 'trace'. They preserve the denotation in the receiving traced
--   arrow, discard the one-knot normal form, and compute the explicit
--   hidden-channel boundary away.
--
-- Two boundaries prevent over-reading this map. "Circuit.Trace" has no named
-- @FreeTrace -> Knot@ conversion, and the machine runners are not identified
-- with free-syntax denotation. The denotation laws claimed here are the ones
-- stated by the owning modules: @run \@Net = eval . melt@ and
-- @observe . encode = eval@. Q and the cross-lane trace conversions are
-- demonstrated in the @circuits-examples@ Body zoo.
--
-- === Streams: the neutral interface
--
-- "Circuit.Uncons" is the neutral stream interface: `Uncons` destructs a
-- stream of tokens, `Cons` and `Snoc` construct one. It knows nothing about
-- channels or state — only about streams. "Circuit.Post" adds posts with
-- authorship, explicit routes, and claimed provenance.
--
-- === Helpers
--
-- "Circuit.Uniform" is the uniform interface vocabulary: @Uniform i o@
-- (positions and directions), the Day-× 'Dirichlet' product and 'Eval'.
-- Function-corner lens helpers live in "Circuit.Channel". The Moore/Mealy
-- universal-pairing programme is optional context, not a prerequisite for
-- this tutorial.
-- "Circuit.Linear" is linear-logic connectives over a base category.
-- "Circuit.Shared" fuses two bodies on one shared channel.
-- "Circuit.Pullback" is linear cotangent maps, the base arrow for
-- reverse-mode gradients. From "Circuit.Channel", 'Poles' is the memoryless
-- corner — 'commit' writing a channel and 'emit' reading it back.
--
-- A 'Poles' channel over the unit carrier fuses with 'bodyAsStep'. The
-- 'Const' wrappers are removed at the function boundary:
--
-- >>> let p = Channel (const ()) (const (Const 42)) :: Poles () (->) () Int
-- >>> case bodyAsStep p of Step f -> payload (f (Const ()))
-- 42
--
-- Pullback nets compose as cotangent chains — the circuits-diff name for
-- this is reverse mode:
--
-- >>> evalPullback (Lift (Pullback (* 2)) .> Lift (Pullback (* 3)) :: Net (,) Pullback Int Int) 1
-- 6
--
-- == Usage
--
-- The library brings its own 'id' and '(.)'. Importing it unqualified
-- alongside Prelude requires hiding the duplicates:
--
-- @
-- import Prelude hiding (id, (.))
-- import Circuit
-- @
--
-- == What is not covered
--
-- This tutorial stops at the API surface. It does not argue the gap
-- between the free syntax and its reference semantics — that check lives
-- in the circuits-axioma suite — and it does not render anything: no
-- string diagrams, no pictures.
module Circuit
  ( -- * Arrows
    module Circuit.Category,
    module Circuit.Traced,
    module Circuit.Tensor,
    module Circuit.Bimonoid,

    -- * Syntax
    module Circuit.Syntax,
    module Circuit.Trace,
    module Circuit.Net,
    module Circuit.Hyper,

    -- * Machines and streams
    module Circuit.Channel,
    module Circuit.Uncons,

    -- * Posts
    module Circuit.Post,

    -- * Helpers
    module Circuit.Uniform,
    module Circuit.Linear,
    module Circuit.Shared,
    module Circuit.Pullback,
  )
where

import Circuit.Bimonoid
import Circuit.Category
import Circuit.Channel
import Circuit.Hyper
import Circuit.Linear
import Circuit.Net
import Circuit.Post
import Circuit.Pullback
import Circuit.Shared
import Circuit.Syntax
import Circuit.Tensor
import Circuit.Trace
import Circuit.Traced
import Circuit.Uncons
import Circuit.Uniform
import Prelude hiding (id, (.))

-- $setup
-- >>> :set -XDataKinds -XLambdaCase
-- >>> import Prelude hiding (id, (.))
-- >>> import Circuit
