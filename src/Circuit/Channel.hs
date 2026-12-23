{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Channels: open two-lane morphisms, padded and fused.
--
-- A @Step@ is a two-lane arrow
--
-- > arr (t ch i) (t' ch' o)
--
-- where one lane carries @ch@\/@ch'@ and the other carries @i@\/@o@. At the
-- pair/function corner one transition is @(ch, i) -> (ch', o)@. A @Step@ has
-- two lanes, and does not yet say which one is the channel.
--
-- For a symmetric tensor the lanes are related by 'braid' on both sides:
-- swapping them is an involution on the raw arrow, and Step-only operations
-- transpose along it. At @(,)@ the symmetry is literal:
-- @Step (,) (,) ch ch' (->) i o@ is @(ch, i) -> (ch', o)@, and swapping gives
-- @(i, ch) -> (o, ch')@.
--
-- Padding breaks that symmetry. A factorisation into legs names one lane as
-- the fresh channel, and whether a step factors that way depends on which lane
-- is named; the padded body, whose fresh channel is the whole input package,
-- exists for every step. With @f = Step (\(s, i) -> (s + i, 0))@, the first
-- lane is a channel: @f@ factors through 'Body' as
-- @Channel (\(s, i) -> s + i) (\m -> (m, 0))@. The transposed arrow has no
-- 'Body' factorisation with the other lane as channel: 'Body' forces the
-- output channel to equal the commit output (@0@ here), and an @emit@ from
-- @0@ cannot produce @s + i@. 'Lens' likewise cannot observe @s + i@ from the
-- old first lane alone.
--
-- Hiding a lane existentially in a @Knot@ and cutting it to @Const@ are the
-- same choice made by elimination: a one-way door that forgets the lane and
-- its capability. The hidden channel type is not recoverable, and an external
-- runner can no longer seed or observe that channel directly. What remains
-- differs: @Knot@ keeps one feedback knot over the hidden channel, while
-- @Const@ makes the channel position phantom and keeps only the payload.
--
-- So the channel is not a property of the arrow; it is the lane you pad into
-- it — @padIn@ tensors the input in, @padOut@ the output. The channel and the
-- plan are one open body: seeding, observation, elimination, feedback, and
-- tape iteration belong to packagings and runners, not to the body itself.
--
-- The factorisations name a lane and trade capability:
--
-- * 'Body' names the diagonal lane, @Channel t t' ch ch' ch' ch' arr i o@:
--   commit produces the fresh channel that emit reads and echoes. Gain: one
--   open transition with a reusable state. Loss: the fresh channel type
--   couples commit's output, emit's input, and emit's emitted channel. @Body@
--   is a public @Channel@ alias, so its exposed @commit@ and @emit@ legs can
--   still be called independently; it is those channel positions that are
--   coupled, not the leg functions.
-- * 'Lens' names the off-diagonal lane, @Channel (,) (,) ch ch' ch ch arr i o@:
--   update produces @ch'@ from @(ch, i)@ while the view observes the old @ch@,
--   which emit echoes beside the observation. Gain: a get/put pair on the old
--   state, with the function-corner helpers 'lens', 'uniformLens',
--   'applyLens', 'composeLens', 'idLens' and the van Laarhoven bridge
--   'asVanLaarhoven'. Loss: the view cannot see the fresh channel or the next
--   input.
-- * 'Moore' names the recurrent diagonal lane,
--   @Channel t (,) ch ch ch ch arr i o@: output depends on the current
--   channel alone, and commit and emit legs stay separate. Emit echoes, so
--   @λ = snd . emit@ and 'Moore' at @(,)@ is exactly 'Lens' at @ch ch@.
--   'Poles' is the memoryless @(Const, Const)@ @Channel@ alias, and a fused
--   'Step' at @(,)@ is a Mealy machine. Gain: separated legs and a recurrent
--   channel; loss: the output cannot depend on the input as it can in a
--   Mealy step.
-- * @Optic@ names an existential residual lane: focus produces the output and
--   a residual @r@, and rebuild consumes that residual with the input. Gain:
--   factorisations related by sliding an arrow across the residual have the
--   same fused arrow. Loss: the residual is hidden rather than a named
--   channel.
-- * @Pro@ names a serial lane: @pre@ reads @(ch, i)@ to @ch@, @pmap@
--   navigates @ch -> ch'@, and @post@ emits @o@ after the navigation,
--   eliminating the output channel at @Const@. Gain: explicit composable
--   navigation. Loss: the channel is cut at @Const@, so a @Pro@-built step
--   is not iterable as an open channel.
--
-- "Circuit.Net" and "Circuit.Knot" keep static wiring inspectable (@Net@,
-- @FreeTrace@); "Circuit.Hyper" is the final continuation encoding, kept as
-- a compact boundary statement rather than a workhorse.
--
-- === Observation output
--
-- 'Step' and 'Channel' are 'Functor' in the observation @o@: 'fmap' moves the
-- emitted output and leaves commit, the emitted channel @ch'@ and the input
-- lane alone. 'Foldable' and 'Traversable' exist only where the arrow's result
-- @arr (t ch i)@ and the emitted tensor @t' ch' o@ are containers — since
-- @Foldable ((->) x)@ does not exist, a function arrow gets 'Functor' alone.
-- 'tape' is the other traversal: it walks an input structure and threads the
-- channel between inputs, while output 'traverse' sequences effects inside one
-- emitted observation.
--
-- Parsing lives in the companion package
-- <https://github.com/tonyday567/circuits-parser> (circuits-parser), where a
-- parser is another two-lane step:
--
-- > newtype Parser m f s a = Parser { unParser :: Step (,) (,) f f (K m) () (These a f) }
--
-- and running one is ordinary:
--
-- > runParserIdentity (char 'a') "abc"
-- > These 'a' "bc"
--
-- The channel lane @f@ carries the remaining input and the interface lane
-- carries the result.
--
-- Runners supply different semantics for the same body. The runner primitives
-- are channel maps and eliminators: 'tape' maps a step over a traversable tape
-- threading the channel, 'seed' supplies a point as the channel, 'seal' drops
-- the final channel, and 'Circuit.Trace.trace' eliminates a hidden
-- channel as feedback. A closed runner is the application
-- @seed c0 (seal (tape step))@, not 'Category' composition of @Step@ (whose
-- instance composes only diagonal steps with one shared channel). Every
-- runner lands in the trivial closed channel @Step (,) (,) () ()@, where
-- @Unit (,) = ()@ and @Unit Either = Void@: the channel has left the type.
--
-- The named runners sit above these primitives: 'scan' and 'fold' iterate an
-- exposed 'Moore' channel over a 'Foldable' tape, and @drop 1 . scan@ keeps
-- only the post-commit observations. The closed @Step (,) (,) () ()@ variants
-- of 'scan' and 'fold' are not library API: they are assemblies of 'seed',
-- 'seal' and 'tape' built and witnessed in the axioma app. The named runners
-- are deliberately specialised to the function/pair corner: 'scan' and 'fold'
-- both speak @Moore (,) ch (->)@; 'tape' is traversable over the interface but
-- still fixes the diagonal @Step (,) (,) ch ch (->)@. A worked example below
-- gives one body different answers under 'scan' and 'Circuit.Trace.trace'.
--
-- Reindexing a channel is not a functorial action. A 'Functor' maps one
-- direction of a type parameter, but a channel slot is consumed by 'commit'
-- and produced by 'emit', so moving between channel representations needs the
-- pair @φ :: ch' -> ch@ (read the new channel in the old basis) and
-- @ψ :: ch -> ch'@ (re-express it), with @φ . ψ = id@ a retraction: @lmap@ on
-- commit's input and @rmap@ on emit's output. That operator (a future
-- @channelMap@) has no client today and is not exported; when one appears the
-- shape is the Moore corner, with laws identity, composition and scan
-- naturality, and the seeded runners stay oblivious. 'tape' is likewise not a
-- 'Traversable' instance of 'Channel': it is a function constrained by
-- @Traversable f@ on the taped input container (a @mapAccumL@), and it
-- remains fused-only.
--
-- A runner respects one composition, not both. 'tape' threads one shared
-- channel sequentially (Step's diagonal 'Category'); 'Circuit.Trace.trace'
-- follows the paired-channel superpose law. With @f (s, i) = (i, i)@ and
-- @g (s, i) = (s, s)@, seed @0@, and tape @[1, 2, 3]@, the shared composition
-- @g . f@ gives @[1, 2, 3]@, while tapping @f@ then @g@ (seeded with @3@)
-- gives @[3, 3, 3]@.
--
-- ('uniformLens' is named for an update that ignores the source channel,
-- distinct from "Circuit.Category", where @Uniform@ names one direction set
-- at every position.)
--
-- There is no separate @Circuit@ sum type: the packagings above are the
-- vocabulary and preserve different capabilities.
--
-- The remainder of this module presents the secondary State/Store/
-- internal-hom and currying views, and the Lens/Body/Optic/Pro
-- factorisations.
module Circuit.Channel
  ( -- * Channels and transitions
    Channel (..),
    Body,
    Lens,
    Optic (..),
    Pro (..),
    Moore,
    Step (..),
    fuse,

    -- * Function-corner lens helpers
    lens,
    uniformLens,
    applyLens,
    composeLens,
    idLens,
    VLens,
    asVanLaarhoven,

    -- * Memoryless channels
    Poles,

    -- * Canonical Moore runners
    scan,
    fold,

    -- * Runner primitives
    tape,
    padIn,
    padOut,
    seed,
    seal,
    seedChannel,
    sealChannel,

    -- * Secondary views: State, Store, currying, and factorisations
    -- $secondaryViews
  )
where

import Circuit.Bimonoid (Copy (..), Discard (..))
import Circuit.Category (Category (..), FunctionLike (..), Profunctor (..), (.>))
import Circuit.Knot (Knot (..))
import Circuit.Tensor (Const (..), ConstInject (..), SemiTensor (..), Symmetric (..), Unital (..), innerSwap, unitl)
import Circuit.Trace (OuterSwap (..))
import Data.Foldable (foldl', foldr)
import Data.Traversable (mapAccumL)
import Prelude hiding (id, init, (.))

-- $setup
-- >>> import Circuit.Category ((.>))
-- >>> import Circuit.Channel
-- >>> import Data.Traversable (mapAccumL)
-- >>> import Circuit.Syntax (run)
-- >>> import Circuit.Tensor (Const (..), payload)
-- >>> import Circuit.Trace (trace)
-- >>> import Data.List.NonEmpty (NonEmpty (..))

-- $secondaryViews
--
-- The leading account is the open two-lane body above. Currying that body
-- into an internal hom is a secondary view of its interface, useful for
-- State, Store, continuation, and hom-residual optic presentations; it does
-- not define what a channel is.
--
-- To start with that view, consider the state monad:
--
-- > s -> (s, o)
--
-- Starting with a state value, the function consumes and then produces an o (which is not the state).
-- In channel terms, this equation means the state is the carried channel and
-- the output is the interface value handed back to the caller.
--
-- Now allow the state to change type as part of the computation, giving
-- 'Circuit.Category.State' (exactly @type State ch ch' o = ch -> (ch', o)@ in
-- "Circuit.Category"):
--
-- > type State ch ch' o = ch -> (ch', o)
--
-- and then let's add in supplying an input.
--
-- > i -> State ch ch' o
-- > i -> ch -> (ch', o)
-- > (ch, i) -> (ch', o)
--
-- and we call this two-lane computational arrow Step.
-- This equation means the per-turn input and the state transition are
-- transported together as one morphism; currying only moves the input into an
-- internal hom when you want the state-monad view.
--
-- > Step t t' ch ch' arr i o ~ (t ch i) `arr` (t' ch' o)
--
-- At the pair/function corner, currying a fused Step gives
--
-- > (ch, i) -> (ch', o)
-- >   ≅ ch -> (i -> (ch', o))
-- >   =  ch -> State i ch' o
--
-- This equation means a curried Step is a stateful function from the old
-- channel alone, with the per-turn input still to come.
--
-- and the comonadic dual is the 'Circuit.Category.Store' synonym in "Circuit.Category",
-- @type Store ch ch' o = (ch, ch' -> o)@.
--
-- This is an internal-hom/State reading: curry places an internal hom in an
-- output slot, @ch -> (i -> (ch', o))@, and eval consumes that hom from an
-- input slot. The hom-residual therefore mediates at the cut between a
-- producer's output slot and a consumer's input slot; the @Optic@ equations
-- below already exhibit it as the hom-residual presentation beside the
-- value-residual one. This complements profunctor-style slot navigation
-- (contravariant input side and covariant output side, with change-of-base
-- movement) without making the concepts synonyms: at fixed
-- channel/tensor/arrow parameters @Step@ already has a 'Category' instance
-- in @i@\/@o@, and an internal hom is a function-space reading of the pair
-- interface, not a definition of profunctoriality. @Pro@ below is one serial
-- factorisation with profunctor-shaped navigation, not the essence of every
-- @Step@.
--
-- This shape also connects to the traced monoidal category provided in this
-- library (@loop@ for arrows, @unfirst@ for profunctors, where @unfirst f a = b where (b, d) = f (a, d)@, and @unleft@ is the 'Either' version), to a Mealy transition in the state machine literature with a typed change in internal state, to @Knot@, and to effects.
--
-- == Relation to profunctors
--
-- 'Circuit.Category.Profunctor' supplies the local @dimap@\/@lmap@\/@rmap@:
-- they move the input contravariantly and the output covariantly, and say
-- nothing about what sits between them. That is the interface lane here,
-- @i@\/@o@, at fixed @t@, @t'@, @ch@, @ch'@ and arrow. 'Step', 'Channel',
-- 'Optic' and 'Pro' all have instances. The pure maps enter the base arrow
-- through 'Circuit.Category.FunctionLike'; the existing 'SemiTensor' actions
-- carry them past the channel wires. No @profunctors@ dependency is needed.
--
-- What @dimap@ cannot see is the middle: the channel slot and the tensor that
-- entangles it with the interface. The instances keep both visible in their
-- parameters rather than fixing @(,)@ or 'Either', so one arrow can still be
-- read at the pair, the sum, @Const@ or @K m@, and which slot counts as the
-- channel stays a packaging decision rather than a fact of the arrow.
--
-- The residual is the middle bit, and it is what this library names three ways:
-- as an internal hom at the cut (@Optic@ — curry places a hom in an output slot
-- and eval consumes it from an input slot), as an explicit middle morphism
-- (@Pro@ — @pre@, @pmap@, @post@), and as the channel payload a runner seeds
-- and observes. None is derivable from @dimap@; each is a commitment about what
-- crosses the cut.
--
-- So: the profunctor shape with the tensor kept in the type and the middle
-- named. There is no @Profunctor@ instance over the channel lane; its separate
-- alignment is the retraction pair @φ@\/@ψ@ (@channelMap@, documented above and
-- unexported for want of a client).
--
-- == Why @Body@, and what the symmetry does not buy
--
-- @Body@ is the diagonal factorisation: commit produces the channel emit reads,
-- and emit echoes it. It is privileged by availability, not by nature —
-- 'padIn' gives every step a body factorisation by making the fresh channel the
-- whole input package, 'padOut' the mirror — so a body is a normal form every
-- step can be brought to. 'fuse' is surjective onto steps and not injective:
-- different bodies fuse to the same step, and what a step lacks is a
-- channel-preserving factorisation, not a body. So the body is a chosen
-- factorisation, and 'fuse' forgets the choice.
--
-- The lens/machine question has a narrow true answer and a false wide one. At
-- the pair/function corner a 'Moore' at @(,)@ is, by definition, a 'Lens' at
-- @ch ch@: commit @(ch, i) -> ch@ is put, emit @ch -> (ch, o)@ is get beside
-- the echo. That is the same corner, not a symmetry argument. The symmetry
-- ('braid') exchanges the lanes of a step, and the transposed arrow need not
-- have a channel-preserving factorisation at all — the padding discussion above
-- gives the counterexample — so a machine is not a lens by exchange, and a lens
-- is not a machine in general.
--
-- == Monadic and comonadic readings
--
-- Both are shapes, not instances: no @Monad@ is declared for @Channel@, and its
-- legs are arrows rather than monadic values, which is exactly what lets them be
-- fused, padded and traced.
--
-- * 'Body' — commit is @(ch, i) -> ch'@, a state action: the shape a monad's
--   bind gives when the channel is threaded from one commit into the next.
-- * 'Lens' — emit is @ch -> (ch', o)@, which is @Circuit.Category.State ch ch' o@
--   exactly, a step of a state read that also hands back the observation. That
--   is why the legs read as put and get: commit @(ch, i) -> ch@ is put, emit's
--   view is get beside the fresh channel.
-- * The comonadic reading is the same view held differently: keep the old
--   channel together with a function from the fresh one
--   (@Circuit.Category.Store ch ch' o@) and observations compose with 'extend'.
--   The vocabulary ('Comonad', 'CoK', 'Dist') and its laws live in
--   @Circuit.Category@ and the axioms; nothing here wires a channel into them,
--   because a channel's legs are arrows, which is what lets them fuse and trace.
-- == Is fusion a source of bugs?
--
-- Searched, 23 Dec: the tree's history has no repair trail for @fuse@. What it
-- has is a set of named hazards, each pinned by a law or an axiom row: @fuse@ is
-- surjective and not injective; there is no inverse, because an unfused emit is
-- blind to the tick input; the closed runners and 'tape' are fused-only; and
-- @fuse (glue b1 b2) = fuse b1 .> fuse b2@ is the square a body pair has to
-- satisfy. The commits that touched fusion in this tree were clarifications
-- (@unfuse@ is 'padIn'; the missing factorisation is channel-preserving), not
-- fixes.
--
-- The fair statement is therefore a cost, not a verdict: fusion drops the seam
-- that two-leg code would inspect, so the laws carry the burden that the types
-- would otherwise carry. That is why the retraction pair and the glue square are
-- axioms rather than prose — but nothing in the record supports "fusion is a
-- major source of bugs" as a description of this library.
--
-- == Cutting a Step
--
-- A step at fully general tensors is one arrow
-- @arr (t ch i) (t' ch' o)@. Two inputs and two outputs in a diagram are
-- projections of that one arrow, not independent arrows in lockstep: the tensor
-- is what makes them look simultaneous. Cutting a step means naming which slots
-- pair with which and producing the legs — commit @(ch, i) -> ch'@ and
-- emit @ch' -> (ch', o)@ for a body, or the 'Pro' split @pre@, @pmap@, @post@
-- for a serial cut. Every box in a box-and-wire picture is a body precisely when
-- its channel can be named; where it cannot, the box stays a step and the cut is
-- unavailable, which is the padding asymmetry above in diagram form.
--
-- A state is privilege; a channel is a commonality.
--
-- In the channel account, a state value is just the payload carried on the
-- channel lane between a commit and a later observation; the interface lane
-- carries the per-turn input and output. Neither lane has intrinsic
-- privilege: which type is called the channel @ch@\/@ch'@ and which is the
-- input/output interface @i@\/@o@ is a convention of the packaging and its
-- runner, which decides which lane is seeded, threaded, observed, hidden, or
-- eliminated.
--
-- An interesting feature of Step is that Step @(s, i) -> (s', o)@ is symmetrical about what is state and what is input and output — it is just as valid to regard @i@ and @o@ as state and @s@ and @s'@ as the arrow.
--
-- This is a major reason why we move from using @s@ and @s'@ to, instead, imagining and representing an interface @i -> o@ dependently entwined with a __channel__ @ch -> ch'@.
--
-- Tensor tension.
--
-- @(,)@ is not the only way to entangle the @ch -> ch'@ and @i -> o@ interfaces. At
--
-- > Either ch i -> Either ch' o
--
-- the two lanes are alternatives rather than companions: each step sees a channel or an input, never both at once. Taking turns versus the cartesian holding hands.
--
-- Both of these are represented by the use of tensors:
--
-- > Step t t' ch ch' arr ~ (t ch i) `arr` (t' ch' o)
-- > Step (,) (,) ch ch' (->) ~ (ch, i) -> (ch', o)
-- > Step Either Either ch ch' (->) ~ Either ch i -> Either ch' o
--
-- The final abstraction is to move from the universe of Haskell functions to abstract arrows or morphisms, giving us our actual Step abstraction:
--
-- > Step t t' ch ch' arr i o ~ (t ch i) `arr` (t' ch' o)
--
-- @Step t t' ch ch'@ can then be seen as structure that can be analysed and considered over the top of an arbitrary @arr i o@, simply as tensored channels sharing computation paths.
--
-- Comonadic side-quest.
--
-- Consider also a comonadic presentation of state:
--
-- > (s, s -> o)
--
-- a held position together with a way of observing from it. Allowing the state to change type gives 'Circuit.Category.Store', position first:
--
-- > type Store ch ch' o = (ch, ch' -> o)
--
-- 'Circuit.Category.State' and 'Circuit.Category.Store' are not independent inventions. The product/exponential adjunction, @F o = (o, s)@ and @U o = s -> o@ with @F ⊣ U@, generates both: 'Circuit.Category.State' is @U . F@, its monad operations the adjunction's unit and @U ε@; 'Circuit.Category.Store' is @F . U@, its comonad operations the counit and @F η@. The laws are the triangle identities, and the operations themselves are forced by parametricity.
--
-- Both are plain type synonyms: the continuation-passing carrier that would
-- mediate them is not part of the library.
--
-- The unit specialisations are already visible directly at the @Step@ level:
--
-- > State  ch ch' o ≅ (ch, ()) -> (ch', o)  ≅ Step ch ch' () o
-- > View   ch o     ≅ (ch, ()) -> ((),  o)  ≅ Step ch ()   () o
-- > Use    ch i     ≅ ((), i)  -> (ch,  ()) ≅ Step () ch   i  ()
-- > Update ch ch' i ≅ (ch, i)  -> (ch', ()) ≅ Step ch ch' i  ()
-- > arr    i  o     ≅ ((), i)  -> ((),  o)  ≅ Step () ()   i  o
--
-- Each line means that fixing an interface to the unit @()@ collapses the
-- two-lane Step to a state, view, use, update, or plain arrow; at the
-- @(,)@/@(->)@ corner every isomorphism here is literal.
--
-- Currying then gives the 'Circuit.Category.State' presentation:
--
-- > Step ch ch' i o
-- >   ≅ (ch, i) -> (ch', o)
-- >   ≅ ch -> State i ch' o
--
-- Source and target swaps are independent:
--
-- > Step ch ch' i o
-- >   ≅ Step i  ch' ch o
-- >   ≅ Step ch o   i  ch'
-- >   ≅ Step i  o   ch ch'
--
-- > ch -> State i ch' o
-- >   ≅ ch -> State i  o   ch'
-- >   ≅ i  -> State ch ch' o
-- >   ≅ i  -> State ch o   ch'
--
-- These equations mean that swapping the channel and interface lanes, or
-- swapping a pre/post channel pair with an input/output pair, is just
-- re-currying; the bare arrow does
-- not privilege either lane.
--
-- Lenses
--
-- Call this off-diagonal channel a lens:
--
-- > Lens ch ch' i o = Channel (,) (,) ch ch' ch ch (->) i o
--
-- Its legs are an update and an echo:
--
-- > update :: (ch, i) -> ch'
-- > emit   :: ch -> (ch, o)
-- > view   = snd . emit
--
-- The echo carries the channel it read, so the fused step keeps both the
-- fresh channel and the observation, and 'seal' is the only projection back
-- to the unit. Currying the update, swapping the pair, and fanning out the
-- shared @ch@ give the 'Circuit.Category.Store' coalgebra presentation
-- without suppressing anything:
--
-- > ((ch, i) -> ch', ch -> (ch, o))
-- >   ≅ (ch -> i -> ch', ch -> (ch, o))
-- >   ≅ (ch -> (ch, o), ch -> i -> ch')
-- >   ≅ ch -> ((ch, o), i -> ch')
--
-- Thus @o@ is the held view and @i@ is the domain of the update function.
-- This equation means a Lens is a Store-shaped coalgebra: the old channel
-- holds the position and the view together, and the update is an
-- @i@-indexed function producing the replacement channel.
--
-- A lens runner uses both legs on the same old channel:
--
-- > lensAsStep = update △ (snd . emit)
--
-- Here @△@ is fanout: @(f △ g) x = (f x, g x)@. Both functions receive the
-- same input. In this case @fst@ supplies the old @ch@ to @emit@, while
-- @update@ also receives @i@. The result is @(ch', o)@; the echoed channel is
-- discarded, which in the generic spelling is one 'discard'.
-- This equation means both legs read the same old channel; @emit@ ignores the
-- input, @update@ consumes it, and fanout pairs the new channel with the
-- old-channel view.
--
-- Bodies
--
-- A 'Body' instead identifies the channel produced by commit with the channel
-- consumed and returned by emit:
--
-- > Body (,) (,) ch ch' (->) i o
-- >   = Channel (,) (,) ch ch' ch' ch' (->) i o
--
-- > commit :: (ch, i) -> ch'
-- > emit   :: ch' -> (ch', o)
--
-- Its runner composes the legs, so emit observes the fresh channel:
--
-- > fuse = emit . commit
--
-- When lens and body channels share their parameters, equality of the two
-- Steps, @update △ view = emit . commit@, says exactly:
--
-- > update (ch, i) = fst (emit (commit (ch, i)))
-- > view ch        = snd (emit (commit (ch, i)))
--
-- The second equation must hold independently of @i@. None of the individual
-- update, view, commit, and emit legs need be equal.
-- In words, equality of the two fused Steps constrains only the two
-- projections of the composite, not the legs separately.
--
-- Lens and body channels need not even share the same channel parameters. If
-- the body's fresh channel is @ch'@ and the lens's result channel is @ch''@, a
-- @toLens :: ch' -> ch''@ adapter generalises the first equation to:
--
-- > toLens (fst (emit (commit (ch, i)))) = update (ch, i)
--
-- The observation legs need opposing adapters. Turning a lens view into a
-- body emit requires observing the lens channel from the fresh body
-- channel:
--
-- > back :: ch' -> ch
-- > emit ch' = (ch', view (back ch'))
--
-- Turning a body emit into a lens view instead requires presenting a lens
-- channel to emit:
--
-- > forward :: ch -> ch'
-- > view ch = snd (emit (forward ch))
--
-- Transition legs may likewise need adapters between @ch''@ and @ch'@. These
-- maps need not be global inverses. For an emit constructed using @back@, the
-- observation equation becomes:
--
-- > view (back (commit (ch, i))) = view ch
--
-- Writing @commit_i ch = commit (ch, i)@, the stronger condition
-- @back . commit_i = id@ is sufficient but not necessary: only the information
-- retained by @view@ must survive the round trip.
--
-- Factorisations
--
-- Bodies and lenses are two ways of busting up a @Step@. Both preserve its
-- channel parameters; one substitutes composition for pairing, the other
-- substitutes fanout for composition:
--
-- > fuse        (Channel commit emit) = Step (commit .> emit)
-- > lensAsStep  (Channel update view) = Step (update △ view)
--
-- Only 'fuse' is exported here. The exact corner reductions are one-line
-- witnesses in the axioma app, kept beside the claims they test.
--
-- Other factorisations are likewise wiring:
--
--   * seeded fold: @step .> copy .> tensor id extract@;
--   * Either source split: @collapse .> elim chLeg iLeg@;
--   * These source split: @theseElim chLeg iLeg bothLeg@;
--   * residual optic: @tensor focus id .> innerSwap .> tensor rebuild id@;
--   * serial profunctor: @pre .> pmap .> post .> constIn@.
--
-- Each is a way to assemble a Step, not another obligatory machine record.
--
-- Optics
--
-- An @Optic@ busts up a transition with an existential residual @r@:
--
-- > focus   :: ch -> (r, o)
-- > rebuild :: (r, i) -> ch'
--
-- Its runner is the heart of the construction:
--
-- > opticAsStep (Optic focus rebuild) =
-- >   Step (tensor focus id .> innerSwap .> tensor rebuild id)
--
-- At the function corner this is:
--
-- > \(ch, i) -> let (r, o) = focus ch in (rebuild (r, i), o)
--
-- The residual is what focus preserves for rebuild. This equation means focus
-- makes the output @o@ available from the old channel, and the residual @r@ is
-- exactly what rebuild still needs from the input to produce @ch'@; the runner
-- swaps the residual past the input and pairs the new channel with the output.
-- A lens can use the old channel itself:
--
-- > r = ch
-- > focus ch = (ch, view ch)
-- > rebuild = update
--
-- Or it can suspend the update in an internal hom:
--
-- > r = i -> ch'
-- > focus ch = (\i -> update (ch, i), view ch)
-- > rebuild (f, i) = f i
--
-- The latter is @ch -> (i -> ch', o) ≅ ch -> Store o i ch'@. Thus the same
-- lens Step has both value-residual and hom-residual presentations.
--
-- This optic shape captures Steps whose @o@ is available from the old @ch@,
-- before @i@ arrives. A fully input-dependent Step needs a more general
-- input-aware residual factorisation.
--
-- Pro
--
-- A @Pro@ is the serial factorisation with an explicit middle morphism:
--
-- > pre  :: arr (t ch i) ch
-- > pmap :: arr ch ch'
-- > post :: arr ch' o
--
-- > proAsStep (Pro pre pmap post) =
-- >   Step (pre .> pmap .> post .> constIn)
--
-- At the function corner @pmap@ is literally @ch -> ch'@. This equation
-- means the input first delivers a channel value, the middle map navigates it,
-- and only then is the output emitted; cutting the output channel at @Const@ is
-- what stops a @Pro@-built step from being iterated as an open channel. This is
-- not an existential residual: Pro insists on naming the navigation between
-- the two channels, and produces its output only after that navigation.
--
-- The middle map can slide into either Body leg:
--
-- > commit = pre .> pmap
-- > emit   = post
--
-- or:
--
-- > commit = pre
-- > emit   = pmap .> post
--
-- Thus Pro is the serial, explicit-middle-morphism factorisation; Optic is
-- the residual-mediated factorisation. Pro is one factorisation, not the
-- essence of every Step. The hom-residual @Optic@ equations above place an
-- internal hom at the cut: curry puts it in an output slot, eval consumes it
-- from an input slot, and the residual mediates between the two; this
-- complements profunctor-style slot navigation without collapsing the
-- internal-hom/State/Store reading into 'the profunctor reading'.

-- | A neutral two-lane morphism, with semantics supplied by its packagings
-- and runners. This is the fused representation of the channel body.
--
-- Start with:
--
-- @
-- arr (t x y) (t' x' y')
-- @
--
-- At the pair/function corner this is one morphism @(x, y) -> (x', y')@,
-- not independent arrows @x -> x'@ and @y -> y'@. Either result may depend
-- on either source. Currying and braiding give two State readings,
-- @y -> State x x' y'@ and @x -> State y y' x'@. The bare arrow chooses
-- neither; 'Circuit.Category.State' is a view, not Step's intrinsic semantics.
--
-- The library parameters @ch ch'@ and @i o@ preserve the channel and
-- interface conventions used by machine composition. They do not remove
-- the underlying symmetry. A body or runner decides which lane is seeded,
-- threaded, observed, hidden, or eliminated.
--
-- The two lanes package the same morphism differently:
--
-- * "Circuit.Channel" — 'Circuit.Channel.Channel' keeps commit and emit independent;
--   'Circuit.Channel.Body' identifies their boundary so
--   'Circuit.Channel.fuse' can land one open transition back here.
-- * "Circuit.Knot" — 'Knot' hides the channel existentially, and
--   its one run is 'Circuit.Trace.trace'.
--
-- 'Circuit.Trace.trace' ties the channel as a fixpoint — lazily at @(,)@,
-- by feedback iteration at 'Either' — while 'Circuit.Channel.scan' and
-- 'Circuit.Channel.fold' iterate over a tape from a supplied channel.
-- The runner is the semantics. Which steps fit which runs:
--
-- * Every step can be paired with a seed; that asks nothing of the
--   underlying morphism.
-- * A step fuses from a channel-preserving 'Circuit.Channel.Body' iff it is
--   Moore-disciplined: the fresh channel is the one it read, and the output
--   reads that channel only, so the step factors as
--   @f x = (k x, e (k x))@. The shift register @\\(s, i) -> (i, s)@ fails
--   here — its output reads the stale channel. Every step still fuses from the
--   padded body, whose fresh channel is the whole input package (@padIn@).
-- * At @(,)@ 'Circuit.Trace.trace' always defines the lazy recursive value
--   @let ~(acc, out) = f (acc, x) in out@. Productivity is demanded only on
--   the output's demand path: demanding the output must not require the
--   recursive channel in a way that never bottoms out in a constructor. An
--   unused recursive channel may remain bottom — @trace (\\(acc, x) ->
--   (acc, x + 1)) 5 == 6@ — while an output that demands the stale channel
--   before its constructor is available, such as the accumulator
--   @\\(n, i) -> (n + i, n + i)@, does not terminate. At 'Either' the trace
--   iterates strictly and productivity is free.
--
-- == Counter and runners
--
-- The counter as a Moore machine: commit adds input to the channel, emit
-- reads it, and the seed belongs to the runner:
--
-- >>> let counter = Channel (\(n, i) -> n + i) (\n -> (n, n)) :: Moore (,) Int (->) Int Int
-- >>> scan 0 counter [1,1,1]
-- [0,1,2,3]
-- >>> fold 0 counter [1,1,1]
-- 3
-- >>> case counter of Channel c e -> snd (e (c (0, 1)))
-- 1
--
-- == A worked example
--
-- The recent-window step is both Moore-disciplined (the window reads the
-- fresh channel) and productive (the channel's constructor is immediate):
--
-- >>> :{
-- let win :: ([Int], Int) -> ([Int], [Int])
--     win (ns, i) = (i : ns, take 3 (i : ns))
-- :}
--
-- As a visible-channel Moore machine over a tape, run by 'scan':
--
-- >>> let m = Channel (\(ns, i) -> i : ns) (\ns -> (ns, take 3 ns)) :: Moore (,) [Int] (->) Int [Int]
-- >>> scan [] m [1,2,3,4]
-- [[],[1],[2,1],[3,2,1],[4,3,2]]
--
-- As a knot, run by 'Circuit.Trace.trace' (the 'Knot' packaging in
-- "Circuit.Knot" folds to exactly this): the channel ties to a constant
-- stream and the window is constant — no tape exists in a knot:
--
-- >>> trace win 7
-- [7,7,7]
--
-- Same step, two runs, different answers: the runner is the semantics.
--
-- == The fused step
--
-- @Step@ packages one two-lane morphism. The channel and interface names follow
-- the library convention; the underlying arrow remains runnerless and
-- open. Category composition uses the diagonal channel and tensor, so
-- consecutive Steps compose through the same interface @arr i o@.
--
-- As a single step, the counter is one morphism @(Int, Int) -> (Int, Int)@:
--
-- >>> let counterStep = Step (\(n, i) -> (n + i, n)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case counterStep of Step f -> f (0, 1)
-- (1,0)
newtype Step t t' ch ch' arr i o = Step {step :: arr (t ch i) (t' ch' o)}

-- | Map a step's input and output interface without changing its channel or
-- tensor parameters.
instance
  (FunctionLike arr, SemiTensor t arr, SemiTensor t' arr) =>
  Profunctor (Step t t' ch ch' arr)
  where
  dimap f g (Step s) =
    Step (tensor (function id) (function f) .> s .> tensor (function id) (function g))
  {-# INLINE dimap #-}

instance (Category arr) => Category (Step t t ch ch arr) where
  id :: forall a. Step t t ch ch arr a a
  id = Step id
  {-# INLINE id #-}

  (.) :: forall a b c. Step t t ch ch arr b c -> Step t t ch ch arr a b -> Step t t ch ch arr a c
  Step g . Step f = Step (g . f)
  {-# INLINE (.) #-}

-- | The separated channel representation: a commit leg and an emit leg with
-- independent channel positions. Composition is available only when an
-- explicit link connects @posti@ to @preo@; neither leg is an obligatory
-- schedule for the other.
data Channel t t' prei posti preo posto arr i o = Channel
  { commit :: arr (t prei i) posti,
    emit :: arr preo (t' posto o)
  }

-- | Map a channel's input and output interface without touching its channel
-- positions. 'FunctionLike' lifts the pure maps into the base arrow; the tensor
-- actions carry them past the pre-input and post-output channel wires.
instance
  (FunctionLike arr, SemiTensor t arr, SemiTensor t' arr) =>
  Profunctor (Channel t t' prei posti preo posto arr)
  where
  dimap f g (Channel c e) =
    Channel
      (tensor (function id) (function f) .> c)
      (e .> tensor (function id) (function g))
  {-# INLINE dimap #-}

-- * Output structure

--
-- These instances act on the observation @o@ only. 'fmap' maps inside the
-- emitted tensor @t' ch' o@; 'foldMap' and 'traverse' fold and sequence the
-- same output. The commit leg is untouched, and so is the emitted channel
-- @ch'@: only the observation changes.
--
-- 'Functor' exists wherever @arr (t ch i)@ and @t' ch'@ are functors — every
-- function arrow qualifies. 'Foldable' and 'Traversable' exist only where both
-- are containers: @Foldable ((->) x)@ does not exist, so a plain function arrow
-- gets 'Functor' alone, while a container-returning arrow supplies the other
-- two.
--
-- This is output structure, not 'tape': 'tape' traverses an *input* structure
-- and threads the channel between elements with a @State ch@ schedule, while
-- these instances sequence effects inside one emitted observation. See 'tape'
-- for the input reading and the two-lane caveat.
instance
  (Functor (arr (t ch i)), Functor (t' ch')) =>
  Functor (Step t t' ch ch' arr i)
  where
  fmap f (Step s) = Step (fmap (fmap f) s)
  {-# INLINE fmap #-}

instance
  (Foldable (arr (t ch i)), Foldable (t' ch')) =>
  Foldable (Step t t' ch ch' arr i)
  where
  foldMap f (Step s) = foldMap (foldMap f) s
  {-# INLINE foldMap #-}

instance
  (Traversable (arr (t ch i)), Traversable (t' ch')) =>
  Traversable (Step t t' ch ch' arr i)
  where
  traverse f (Step s) = Step <$> traverse (traverse f) s

instance
  (Functor (arr preo), Functor (t' posto)) =>
  Functor (Channel t t' prei posti preo posto arr i)
  where
  fmap f (Channel c e) = Channel c (fmap (fmap f) e)
  {-# INLINE fmap #-}

instance
  (Foldable (arr preo), Foldable (t' posto)) =>
  Foldable (Channel t t' prei posti preo posto arr i)
  where
  foldMap f (Channel _ e) = foldMap (foldMap f) e
  {-# INLINE foldMap #-}

instance
  (Traversable (arr preo), Traversable (t' posto)) =>
  Traversable (Channel t t' prei posti preo posto arr i)
  where
  traverse f (Channel c e) = Channel c <$> traverse (traverse f) e

-- | The diagonal open-transition @Channel@ alias: @ch@ is the incoming
-- channel, @ch'@ the fresh one. Commit produces the channel that emit
-- consumes and echoes.
type Body t t' ch ch' arr i o = Channel t t' ch ch' ch' ch' arr i o

-- | The off-diagonal @Channel@ alias whose update produces @ch'@ while its
-- emit echoes the old @ch@ beside the view:
--
-- @
-- update :: (ch, i) -> ch'
-- emit   :: ch -> (ch, o)
-- view   = snd . emit
-- @
--
-- Hosts the function-corner lens helpers 'lens', 'uniformLens', 'applyLens',
-- 'composeLens', 'idLens', and the van Laarhoven bridge 'asVanLaarhoven'.
-- The echo is the lawful Store reading: an emit that pinned the channel to
-- @()@ would lose the position it read, and 'seal' is the one place the unit
-- comes back.
--
-- At the value level, @Channel update emit@ is the natural construction.
type Lens ch ch' arr i o = Channel (,) (,) ch ch' ch ch arr i o

-- | The recurrent separated @Channel@ alias for a generalised Moore machine:
-- @Channel t (,) ch ch ch ch arr i o@. At the pair/function corner, 'commit'
-- and 'emit' are:
--
-- @
-- δ  :: (ch, i) -> ch
-- ε  :: ch -> (ch, o)
-- λ  = snd . ε
-- @
--
-- Emit echoes the channel it read, so 'Moore' at @(,)@ is exactly 'Lens' at
-- @ch ch@, and 'seal' recovers the older @()@-emitting routing. Output depends
-- on the current channel alone, as in a Moore machine (Moore, 1956), rather
-- than on channel and input together as in a Mealy machine. The initial channel
-- belongs to the runner or an upstream channel; no finiteness restriction is
-- imposed.
--
-- Type identity: @Moore (,) ch arr i o = Lens ch ch arr i o@ holds by
-- definition, not by an adapter. The Moore discipline — commit produces the
-- fresh channel and emit reads it alone, neither leg consulting the input —
-- belongs to the 'Body' factorisation; @Lens ch ch'@ with @ch \/= ch'@ is the
-- only thing the Lens name adds. These are three names for specialisations of
-- 'Channel', which the documentation leads with.
type Moore t ch arr i o = Channel t (,) ch ch ch ch arr i o

-- | Fuse a body into a 'Step' by substituting composition for pairing:
-- @commit .> emit@. Emit observes the fresh channel, and the body's channel
-- parameters are preserved in the resulting step.
--
-- >>> let body = Channel (\(n, i) -> n + i) (\n -> (n, n * 10)) :: Body (,) (,) Int Int (->) Int Int
-- >>> case fuse body of Step f -> f (3, 4)
-- (7,70)
--
-- This is the only body-to-step conversion the library exports. The other
-- corners are explanation, witnessed in the axioma app: a lens busts up by
-- fanout rather than composition, an optic through an existential residual,
-- a pro through an explicit middle morphism and a cut at @Const@, and a knot
-- by hiding the channel existentially. They are separate one-liners because
-- their inputs, constraints, and result tensors differ; none of them is a
-- factorisation law, and only this one has external callers.
--
-- 'fuse' is surjective but not injective. Every step has a body: @padIn@ pads
-- the input lane into the channel and @padOut@ pads the output lane in, and
-- both are sections — @fuse . padIn = id@ and @fuse . padOut = id@ — differing
-- only in which end becomes the carried channel. What a step may lack is a
-- *channel-preserving* factorisation, a body whose fresh channel is the channel
-- it read: @fuse@ composes the legs, so such a body yields a step that reads
-- the fresh channel alone, @f x = (k x, e (k x))@. A shift register
-- @\(s, i) -> (i, s)@ reads the stale channel and has no factorisation of that
-- shape; its bodies are the padded ones, whose fresh channel is one lane of the
-- pair tensored with the other, so a shift register's fibre is empty only after
-- 'Body' is narrowed to channel-preserving bodies. Nor is a factorisation
-- unique: bodies that slide an arrow across the emit/commit boundary, or cut a
-- wider body, fuse to the same step.
--
-- >>> let shift = Step (\(s, i) -> (i, s)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case (fuse (padIn shift), fuse (padOut shift)) of (Step f, Step g) -> (f (3, 4), g (3, 4))
-- ((4,3),(4,3))
--
-- Two bodies meet at a middle channel through their shared @emit .> commit@
-- boundary (@glue@), and fusion turns that assembly into 'Category'
-- composition:
--
-- > fuse (glue b1 b2) = fuse b1 .> fuse b2
--
-- The square is theory, not an exported assembly: @glue@ has no unit body,
-- because committing and emitting at @id@ would force the fresh channel to be
-- two different types at once, so it is not a category either. What the square
-- records is that the fused step of an assembly is the composite of the fused
-- steps, with legs @commit1 .> emit1 .> commit2@ and @emit2@. The axioma app
-- carries both the local @glue@ and this square.
fuse :: (Category arr) => Channel t t' prei posti posti posto arr i o -> Step t t' prei posto arr i o
fuse (Channel k p) = Step (p . k)

-- | Pad the input lane into the channel: commit is the identity on the
-- two-lane input and emit is the step itself, so the fresh channel is
-- @t ch i@ — the original channel @ch@ with the input @i@ tensored in. 'fuse'
-- recovers the step, @fuse . padIn = id@. This is the body every step has, so
-- 'fuse' is surjective; it is not a channel-preserving factorisation, because
-- the fresh channel is the input package rather than @ch@.
--
-- The mirror, 'padOut', is the same padding at the other end: commit is the
-- step and emit the identity, so its fresh channel is @t' ch' o@ — the emitted
-- channel @ch'@ with the output @o@ tensored in — and @fuse . padOut = id@ as
-- well. The two sections differ only in which end of the step becomes the
-- carried channel, and both pad to the same fused step; both are exported.
--
-- >>> let shift = Step (\(s, i) -> (i, s)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case padIn shift of Channel k p -> (k (3, 4), p (8, 7))
-- ((3,4),(7,8))
--
-- Padding is stable under repetition — @prei@ is left alone and
-- @posti@/@preo@ become @t prei i@ — so a second pad has the same type and the
-- same legs. Its job in the API is to name the channel slots a step leaves
-- implicit, which lets the runner primitives be stated on 'Channel' and
-- specialised to 'Step' as corollaries.
padIn :: (Category arr) => Step t t' ch ch' arr i o -> Channel t t' ch (t ch i) (t ch i) ch' arr i o
padIn (Step f) = Channel id f

-- | Pad the output lane into the channel: commit is the step and emit is the
-- identity, so the fresh channel is @t' ch' o@ — the emitted channel @ch'@
-- with the output @o@ tensored in. 'fuse' recovers the step,
-- @fuse . padOut = id@; it is the mirror of 'padIn', differing only in which
-- end of the step becomes the carried channel.
--
-- >>> let shift = Step (\(s, i) -> (i, s)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case padOut shift of Channel k p -> (k (3, 4), p (8, 7))
-- ((4,3),(8,7))
padOut :: (Category arr) => Step t t' ch ch' arr i o -> Channel t t' ch (t' ch' o) (t' ch' o) ch' arr i o
padOut (Step f) = Channel f id

-- | Build a function-corner lens from a view and an update.
--
-- 'Lens' keeps Channel's order @ch ch' i o@: @Lens s t (->) i o@ is an update
-- @(s, i) -> t@ and an echo @s -> (s, o)@ whose second component is the view.
-- The view reads the held @o@ from the old channel; the update consumes @i@.
-- Compare the old pair lens @Lens s t a b@ = @(get :: s -> a, put :: s -> b -> t)@:
-- here @a = o@, @b = i@, and the legs are ordered @(update, emit)@.
--
-- The function-corner lens helpers ('lens', 'uniformLens', 'applyLens',
-- 'composeLens', 'idLens', 'asVanLaarhoven') are live client API
-- (circuits-diagrams, circuits-pca, circuits-sysl). The name @lens@ can collide
-- with an optics library's lens when both are imported unqualified; clients
-- import it explicitly or via an alias.
--
-- >>> let l = lens even (\n c -> replicate n c) :: Lens Int String (->) Char Bool
-- >>> case l of Channel u v -> (u (3, 'x'), v 3)
-- ("xxx",(3,False))
lens :: (s -> o) -> (s -> i -> t) -> Lens s t (->) i o
lens view update = Channel (uncurry update) (\s -> (s, view s))

-- | The uniform lens: the update ignores the source channel.
--
-- Distinct from a @Uniform@ interface, where "uniform" names one direction set
-- at every position.
--
-- >>> let l = uniformLens show (\c -> [c, c]) :: Lens Int String (->) Char String
-- >>> case l of Channel u v -> (u (2, 'k'), v 2)
-- ("kk",(2,"2"))
uniformLens :: (s -> o) -> (i -> t) -> Lens s t (->) i o
uniformLens view update = Channel (\(_, i) -> update i) (\s -> (s, view s))

-- | Apply a function-corner lens: the view, then the update section.
--
-- >>> let l = lens even (\n c -> replicate n c) :: Lens Int String (->) Char Bool
-- >>> let (o, put) = applyLens l 3 in (o, put 'x', put 'y')
-- (False,"xxx","yyy")
applyLens :: Lens s t (->) i o -> s -> (o, i -> t)
applyLens (Channel update view) s = (snd (view s), \i -> update (s, i))

-- | Compose function-corner lenses: @composeLens g f@ runs @f@ then @g@.
-- The view passes forward through both views; the update threads back
-- through @f@, feeding @g@ the old view of @f@. The result echoes the channel
-- it read, like either input lens.
--
-- >>> let f = lens even (\n c -> replicate n c) :: Lens Int String (->) Char Bool
-- >>> let g = lens (\b -> if b then (1 :: Integer) else 0) (\b x -> if b || x == 0 then 'T' else 'F') :: Lens Bool Char (->) Double Integer
-- >>> let (o, put) = applyLens (composeLens g f) 3 in (o, put 2.5)
-- (0,"FFF")
composeLens :: Lens a b (->) d c -> Lens s t (->) b a -> Lens s t (->) d c
composeLens (Channel ug vg) (Channel uf vf) =
  Channel
    (\(s, d) -> uf (s, ug (snd (vf s), d)))
    (\s -> (s, snd (vg (snd (vf s)))))

-- | The identity lens, the unit of 'composeLens'. The objects it fixes are
-- pairs @(s, t)@: commit is the second projection and emit is its diagonal,
-- so the view reads @s@ and the update replaces @t@.
--
-- >>> let (o, put) = applyLens idLens 7 :: (Int, Int -> Int) in (o, put 9)
-- (7,9)
idLens :: Lens s t (->) t s
idLens = Channel snd (\x -> (x, x))

-- | A standard van Laarhoven lens, the foreign vocabulary for the same
-- get/put pair. Polymorphic in a base 'Functor' only, so @Const@ and
-- @Identity@ recover the view and the update.
type VLens s t a b = forall f. (Functor f) => (a -> f b) -> s -> f t

-- | Present a 'Lens' as a van Laarhoven lens: read the view, run the
-- continuation, and commit the result against the old channel.
--
-- This is the power-equality bridge. 'composeLens' with 'idLens' is our
-- category on pairs, and the two equations @asVanLaarhoven idLens = id@ and
-- @asVanLaarhoven (composeLens g f) = asVanLaarhoven f . asVanLaarhoven g@
-- show that the two spellings carry the same laws, so clients may use the
-- @lens@ or @optics@ vocabulary on @asVanLaarhoven l@ without circuits taking
-- the dependency.
asVanLaarhoven :: Lens s t (->) b a -> VLens s t a b
asVanLaarhoven l p s = (\b -> commit l (s, b)) <$> p (snd (emit l s))

-- | A residual-mediated factorisation. Focus produces the output and a
-- residual; rebuild consumes that residual with the input. The residual is
-- existential, so factorisations related by sliding an arrow across it have
-- the same fused arrow.
--
-- Its fused step (a witness in the axioma app) is
--
-- > Step (tensor focus id .> innerSwap .> tensor rebuild id)
--
-- which at the function corner is @\(ch, i) -> let (r, o) = focus ch in
-- (rebuild (r, i), o)@. The residual is hidden rather than named, which is
-- the capability this packaging gives up.
data Optic t ch ch' arr i o
  = forall r. Optic (arr ch (t r o)) (arr (t r i) ch')

-- | Map an optic's interface by post-mapping focus and pre-mapping rebuild.
-- The existential residual and both channel positions stay unchanged.
instance
  (FunctionLike arr, SemiTensor t arr) =>
  Profunctor (Optic t ch ch' arr)
  where
  dimap f g (Optic focus rebuild) =
    Optic
      (focus .> tensor (function id) (function g))
      (tensor (function id) (function f) .> rebuild)
  {-# INLINE dimap #-}

-- | A serial factorisation with an explicit morphism between old and fresh
-- channels. The output is produced after that navigation.
--
-- The fused step (witnessed in the axioma app) composes its three legs and
-- eliminates the output channel at @Const@:
--
-- > Step (pre .> pmap .> post .> constIn)
--
-- so the output channel becomes phantom and only the payload survives; that
-- cut is what stops a @Pro@-built step from iterating as an open channel.
-- The middle map slides into either body leg: as @commit = pre .> pmap@ with
-- @emit = post@, or as @commit = pre@ with @emit = pmap .> post@.
data Pro t ch ch' arr i o = Pro
  { pre :: arr (t ch i) ch,
    pmap :: arr ch ch',
    post :: arr ch' o
  }

-- | Map a pro's interface at its two outer legs. The explicit channel
-- navigation is untouched.
instance
  (FunctionLike arr, SemiTensor t arr) =>
  Profunctor (Pro t ch ch' arr)
  where
  dimap f g (Pro a n o) =
    Pro (tensor (function id) (function f) .> a) n (o .> function g)
  {-# INLINE dimap #-}

-- | The memoryless @(Const, Const)@ @Channel@ alias: one write leg and one
-- read leg, with no previous channel entering either operation.
--
-- A 'Poles' channel over the unit carrier fuses with 'fuse'; the
-- @Const@ wrappers are removed at the function boundary:
--
-- >>> let p = Channel (const ()) (const (Const 42)) :: Poles () (->) () Int
-- >>> case fuse p of Step f -> payload (f (Const ()))
-- 42
type Poles ch arr i o = Channel Const Const ch ch ch ch arr i o

-- | Observe the supplied channel before consuming input, then run every input
-- through ordinary commit and observe the fresh channel. Only commit-produced
-- channels feed later inputs. Empty input returns the singleton initial
-- observation. A productive @Foldable.foldr@ keeps output incremental on
-- infinite input.
--
-- >>> let sumM = Channel (uncurry (+)) (\c -> (c, c)) :: Moore (,) Int (->) Int Int
-- >>> scan 0 sumM (1 :| [2,3,4] :: NonEmpty Int)
-- [0,1,3,6,10]
-- >>> scan 0 sumM ([] :: [Int])
-- [0]
-- >>> take 4 (scan 0 sumM [1..])
-- [0,1,3,6]
-- >>> drop 1 (scan 0 sumM [1,2,3,4])
-- [1,3,6,10]
scan :: (Foldable f) => ch -> Moore (,) ch (->) i o -> f i -> [o]
scan ch0 (Channel c e) input =
  snd (e ch0) : foldr step (const []) input ch0
  where
    observe = snd . e
    step i k ch =
      let ch' = c (ch, i)
       in observe ch' : k ch'

-- | Commit every input from the supplied channel and observe only the final
-- channel. Empty input observes the supplied channel. @Foldable.foldl'@ forces
-- each commit-produced channel to weak-head normal form, so a result requires
-- finite input.
--
-- >>> let sumM = Channel (uncurry (+)) (\c -> (c, c)) :: Moore (,) Int (->) Int Int
-- >>> fold 0 sumM (1 :| [2,3,4] :: NonEmpty Int)
-- 10
-- >>> fold 0 sumM (1 :| [] :: NonEmpty Int)
-- 1
-- >>> fold 0 sumM ([] :: [Int])
-- 0
fold :: (Foldable f) => ch -> Moore (,) ch (->) i o -> f i -> o
fold ch0 (Channel c e) =
  (snd . e) . foldl' (curry c) ch0

-- * Runner primitives

-- | Channel map: run a step over a traversable tape, keeping the channel.
--
-- The channel is threaded sequentially through the inputs with
-- 'Data.Traversable.mapAccumL', respecting Step's diagonal 'Category'
-- composition. Tapping @f@ and then @g@ starts @g@ from a fresh seed rather
-- than passing @f@'s final channel; see the module header for the
-- shared-versus-paired caveat.
--
-- The 'Traversable' constraint is on the input tape; the outputs come back in a
-- container of the same shape, not in a second stream. The output
-- 'Functor'/'Foldable'/'Traversable' instances on 'Step' and 'Channel' are the
-- other traversal: they act inside one emitted observation and never walk the
-- input tape, while 'tape' threads the channel between inputs. Two different
-- 'Traversable' notions, one on @i@ and one on @o@; do not read one for the
-- other. And the loop itself is the standard traversal: a step
-- @f c x = (c', o)@ is the transition of the action @State (\c -> f c x)@, so
-- @mapAccumL f c0 xs@ and
-- @runState (traverse (\x -> State (\c -> f c x)) xs) c0@ are the same
-- expression. So the native presentation is the industry one -- call
-- @mapAccumL@, or @traverse@ in @State@, when the container is 'Traversable',
-- and the client keeps the behaviour without the library owning a class for it.
-- Only a representation that offers 'Circuit.Uncons.uncons' and no
-- 'Traversable' needs the recursion, and @Axioma.Uncons@ witnesses that the
-- recursion agrees.
--
-- This primitive is fused-only: a tape of runs leaves one channel behind, so a
-- separated body cannot express it (one commit would have to emit an
-- observation per input). 'seed' and 'seal' each touch one channel slot and do
-- have body-level forms; this is where the two families meet.
--
-- >>> let inc = Step (\(c, i) -> (c + i, c + i)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case tape inc of Step f -> f (0, [1,2,3 :: Int])
-- (6,[1,3,6])
-- >>> case tape inc of Step f -> (f (0, [1,2,3 :: Int]), mapAccumL (\c i -> (c + i, c + i)) 0 [1,2,3 :: Int])
-- ((6,[1,3,6]),(6,[1,3,6]))
tape :: (Traversable f) => Step (,) (,) ch ch (->) i o -> Step (,) (,) ch ch (->) (f i) (f o)
tape (Step f) = Step (uncurry (mapAccumL (curry f)))

-- | Seed a body at its pre-channel: fix the old channel from a point, so
-- commit no longer takes one. The slot this touches is @prei@; the emitted
-- channel is untouched.
--
-- >>> let body = Channel (\(n, i) -> n + i) (\n -> (n, n)) :: Body (,) (,) Int Int (->) Int Int
-- >>> case seedChannel 10 body of Channel c _ -> c ((), 5)
-- 15
seedChannel :: ch -> Channel (,) t' ch posti preo posto (->) i o -> Channel (,) t' () posti preo posto (->) i o
seedChannel c0 (Channel c e) = Channel (\((), i) -> c (c0, i)) e

-- | Seal a body's emitted channel at the tensor unit: the one projection that
-- throws the channel away, and the only place the unit reappears after the
-- echo change. The slot this touches is @posto@; commit is untouched.
--
-- >>> let body = Channel (\(n, i) -> n + i) (\n -> (n, n)) :: Body (,) (,) Int Int (->) Int Int
-- >>> case sealChannel body of Channel _ e -> e 3
-- ((),3)
sealChannel :: Channel t (,) prei posti preo ch (->) i o -> Channel t (,) prei posti preo () (->) i o
sealChannel (Channel c e) = Channel c (\p -> let (_, o) = e p in ((), o))

-- | The 'Step' corollary of 'seedChannel': supply a point as the channel on the
-- input side, so the channel type becomes the tensor unit, @()@ for @(,)@.
--
-- Apply it to a 'seal'-closed tape with function application,
-- @seed c0 (seal (tape step))@, not 'Category' composition, which is
-- diagonal-only for @Step@.
--
-- >>> let inc = Step (\(c, i) -> (c + i, c + i)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case seed 10 inc of Step f -> f ((), 5)
-- (15,15)
seed :: ch -> Step (,) (,) ch ch' (->) i o -> Step (,) (,) () ch' (->) i o
seed c0 = fuse . seedChannel c0 . padIn

-- | The 'Step' corollary of 'sealChannel': the channel type becomes @()@.
--
-- >>> let inc = Step (\(c, i) -> (c + i, c + i)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case seal inc of Step f -> f (3, 4)
-- ((),7)
seal :: Step (,) (,) ch ch' (->) i o -> Step (,) (,) ch () (->) i o
seal = fuse . sealChannel . padIn
