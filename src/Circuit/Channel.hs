{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Channels: open two-lane morphisms, unfused and fused.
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
-- swapping them is an involution on the raw arrow ('swapLanes'), and
-- Step-only operations transpose along it. At @(,)@ the symmetry is literal:
-- @Step (,) (,) ch ch' (->) i o@ is @(ch, i) -> (ch', o)@, and swapping gives
-- @(i, ch) -> (o, ch')@.
--
-- Unfusing breaks that symmetry. A factorisation into legs names one lane as
-- the channel, and whether a step factors at all depends on which lane is
-- named. With @f = Step (\(s, i) -> (s + i, 0))@, the first lane is a
-- channel: @f@ factors through 'Body' as
-- @Channel (\(s, i) -> s + i) (\m -> (m, 0))@. The transposed arrow has no
-- 'Body' factorisation with the other lane as channel: 'Body' forces the
-- output channel to equal the commit output (@0@ here), and an @emit@ from
-- @0@ cannot produce @s + i@. 'Lens' likewise cannot observe @s + i@ from the
-- old first lane alone.
--
-- Hiding a lane existentially in a @Knot@ ('stepAsKnot') and cutting it to
-- @Const@ ('proAsStep') are the same choice made by elimination: a one-way
-- door that forgets the lane and its capability. The hidden channel type is
-- not recoverable, and an external runner can no longer seed or observe that
-- channel directly. What remains differs: @Knot@ keeps one feedback knot over
-- the hidden channel, while @Const@ makes the channel position phantom and
-- keeps only the payload.
--
-- So the channel is not a property of the arrow; it is the lane you chose when
-- you unfused it. The channel and the plan are one open body: seeding,
-- observation, elimination, feedback, and tape iteration belong to packagings
-- and runners, not to the body itself.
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
--   'Mealy' is the fused @Step@ machine alias; 'Poles' is the memoryless
--   @(Const, Const)@ @Channel@ alias. Gain: separated legs and a recurrent
--   channel; loss: the output cannot depend on the input as it can in a
--   'Mealy' step.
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
-- "Circuit.Net" and "Circuit.Trace" keep static wiring inspectable (@Net@,
-- @FreeTrace@); "Circuit.Hyper" is the final continuation encoding, kept as
-- a compact boundary statement rather than a workhorse.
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
-- the final channel, and 'Circuit.Traced.trace' eliminates a hidden
-- channel as feedback. A closed runner is the application
-- @seed c0 (seal (tape step))@, not 'Category' composition of @Step@ (whose
-- instance composes only diagonal steps with one shared channel). Every
-- runner lands in the trivial closed channel @Step (,) (,) () ()@, where
-- @Unit (,) = ()@ and @Unit Either = Void@: the channel has left the type.
--
-- The named runners sit above these primitives: 'scan' and 'fold' iterate an
-- exposed 'Moore' channel over a 'Foldable' tape ('scanM' and 'foldM' are
-- list specialisations; 'scanM_' drops the initial observation), while
-- 'scanAsStep' and 'foldAsStep' are the same list runs as closed
-- @Step (,) (,) () ()@ arrows. 'scanAsStep' keeps the incremental tape path
-- and includes the initial observation of the seed up front. 'foldAsStep'
-- shares the strict @foldl'@ commit path of 'fold'/'foldM', forces each
-- intermediate commit-produced channel to weak-head normal form, and keeps
-- only the final emit; like 'fold', it therefore requires finite input.
-- Neither is the universal runner. The named runners are deliberately
-- specialised to the function/pair corner: 'scan', 'fold', 'scanM', 'foldM',
-- 'scanM_', 'scanAsStep' and 'foldAsStep' all speak @Moore (,) ch (->)@ (and
-- closed @Step (,) (,) () () (->)@); only 'tape' is 'Traversable'-generic
-- while still fixing @Step (,) (,) ch ch (->)@. A worked example below gives
-- one body different answers under 'scanM' and 'Circuit.Traced.trace'.
--
-- A runner respects one composition, not both. 'tape' threads one shared
-- channel sequentially (Step's diagonal 'Category'); 'Circuit.Traced.trace'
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
    Mealy,
    Moore,
    Step (..),
    swapLanes,
    stepAsKnot,
    bodyAsStep,
    glue,
    lensAsStep,
    opticAsStep,
    proAsStep,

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
    scanM,
    scanM_,
    foldM,

    -- * Runner primitives
    tape,
    seed,
    seal,

    -- * Closed runner helpers
    scanAsStep,
    foldAsStep,

    -- * Secondary views: State, Store, currying, and factorisations
    -- $secondaryViews
  )
where

import Circuit.Bimonoid (Copy (..), Discard (..))
import Circuit.Category (Category (..), (.>))
import Circuit.Tensor (Const (..), ConstInject (..), SemiTensor (..), Symmetric (..), Unital (..), innerSwap, unitl)
import Circuit.Trace (Knot (..))
import Circuit.Traced (OuterSwap (..))
import Data.Foldable (foldl', foldr)
import Data.Traversable (mapAccumL)
import Prelude hiding (id, init, (.))

-- $setup
-- >>> import Circuit.Category ((.>))
-- >>> import Circuit.Channel
-- >>> import Circuit.Syntax (run)
-- >>> import Circuit.Tensor (Const (..), payload)
-- >>> import Circuit.Traced (trace)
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
-- swapping old/new with input/output, is just re-currying; the bare arrow does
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
-- > Body (,) (,) ch new (->) i o
-- >   = Channel (,) (,) ch new new new (->) i o
--
-- > commit :: (ch, i) -> new
-- > emit   :: new -> (new, o)
--
-- Its runner composes the legs, so emit observes the fresh channel:
--
-- > bodyAsStep = emit . commit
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
-- the body's fresh channel is @new@ and the lens's result channel is @ch'@, a
-- @toLens :: new -> ch'@ adapter generalises the first equation to:
--
-- > toLens (fst (emit (commit (ch, i)))) = update (ch, i)
--
-- The observation legs need opposing adapters. Turning a lens view into a
-- body emit requires observing the old lens channel from the fresh body
-- channel:
--
-- > back :: new -> ch
-- > emit new = (new, view (back new))
--
-- Turning a body emit into a lens view instead requires presenting an old lens
-- channel to emit:
--
-- > forward :: ch -> new
-- > view ch = snd (emit (forward ch))
--
-- Transition legs may likewise need adapters between @ch'@ and @new@. These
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
-- > bodyAsStep (Channel commit emit) = Step (commit .> emit)
-- > lensAsStep (Channel update view) = Step (update △ view)
--
-- Other recorded factorisations are similarly just legs and wiring:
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
--   'Circuit.Channel.bodyAsStep' can land one open transition back here.
-- * "Circuit.Trace" — 'Circuit.Trace.Knot' hides the channel
--   existentially, and its one run is 'Circuit.Traced.trace'.
--
-- 'Circuit.Traced.trace' ties the channel as a fixpoint — lazily at @(,)@,
-- by feedback iteration at 'Either' — while 'Circuit.Channel.scanM' and
-- 'Circuit.Channel.foldM' iterate over a tape from a supplied channel.
-- The runner is the semantics. Which steps fit which runs:
--
-- * Every step can be paired with a seed; that asks nothing of the
--   underlying morphism.
-- * A step fuses from a 'Circuit.Channel.Body' iff it is
--   Moore-disciplined: the output reads the fresh channel only, so the
--   step factors as @f x = (k x, e (k x))@. The shift register
--   @\\(s, i) -> (i, s)@ fails here — its output reads the stale
--   channel.
-- * At @(,)@ 'Circuit.Traced.trace' always defines the lazy recursive value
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
-- >>> scanM 0 counter [1,1,1]
-- [0,1,2,3]
-- >>> foldM 0 counter [1,1,1]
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
-- As a visible-channel Moore machine over a tape, run by 'scanM':
--
-- >>> let m = Channel (\(ns, i) -> i : ns) (\ns -> (ns, take 3 ns)) :: Moore (,) [Int] (->) Int [Int]
-- >>> scanM [] m [1,2,3,4]
-- [[],[1],[2,1],[3,2,1],[4,3,2]]
--
-- As a knot, run by 'Circuit.Traced.trace' (the 'Circuit.Trace.Knot'
-- packaging folds to exactly this): the channel ties to a constant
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

-- | Hide the diagonal channel of a fused @Step@ as a @Knot@.
--
-- The underlying arrow is unchanged; 'Circuit.Syntax.run' eliminates the
-- resulting @Knot@ with 'Circuit.Traced.trace'. The conversion is total and
-- lossless at the body level. There is no general inverse: @Knot@ hides the
-- channel type existentially, so an outside runner cannot recover or seed it.
--
-- >>> run (stepAsKnot (Step (\(s, i) -> (i : s, take 3 (i : s))) :: Step (,) (,) [Int] [Int] (->) Int [Int])) 7
-- [7,7,7]
--
-- At the function corner @run (stepAsKnot (Step f)) = trace f@ for
-- productive feedback; the body is unchanged and the channel remains merely
-- hidden until the runner eliminates it.
stepAsKnot :: Step t t s s arr a b -> Knot t arr a b
stepAsKnot (Step f) = Knot f

instance (Category arr) => Category (Step t t ch ch arr) where
  id :: forall a. Step t t ch ch arr a a
  id = Step id
  {-# INLINE id #-}

  (.) :: forall a b c. Step t t ch ch arr b c -> Step t t ch ch arr a b -> Step t t ch ch arr a c
  Step g . Step f = Step (g . f)
  {-# INLINE (.) #-}

-- | Swap the two lanes of a @Step@ using 'braid' on both sides.
--
-- This is the lane symmetry that unfusing breaks: the swapped step is the
-- same raw arrow with the channel and interface exchanged. The swap is an
-- involution.
--
-- >>> let f = Step (\(s, i) -> (s + i, 0)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case swapLanes f of Step g -> g (3, 2)
-- (0,5)
-- >>> case swapLanes (swapLanes f) of Step g -> g (2, 3)
-- (5,0)
swapLanes :: (Symmetric t arr) => Step t t ch ch' arr i o -> Step t t i o arr ch ch'
swapLanes (Step f) = Step (braid . f . braid)

-- | The separated channel representation: a commit leg and an emit leg with
-- independent channel positions. Composition is available only when an
-- explicit link connects @posti@ to @preo@; neither leg is an obligatory
-- schedule for the other.
data Channel t t' prei posti preo posto arr i o = Channel
  { commit :: arr (t prei i) posti,
    emit :: arr preo (t' posto o)
  }

-- | The diagonal open-transition @Channel@ alias. Commit produces the fresh
-- channel consumed and returned by emit.
type Body t t' old new arr i o = Channel t t' old new new new arr i o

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

-- | The fused @Step@ machine alias: one transition whose output may depend on
-- both channel and input (Mealy). At the pair/function corner this is
-- @(ch, i) -> (ch', o)@, pairing the transition and output functions of a
-- Mealy machine. The tensor, arrow, and channel types are generalised; there
-- is no finiteness restriction, and the initial channel belongs to the runner.
type Mealy t t' ch ch' arr i o = Step t t' ch ch' arr i o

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
-- than on channel and input together as in a 'Mealy'. The initial channel
-- belongs to the runner or an upstream channel; no finiteness restriction is
-- imposed.
type Moore t ch arr i o = Channel t (,) ch ch ch ch arr i o

-- | The factorisation conversions ('stepAsKnot', 'bodyAsStep', 'lensAsStep',
-- 'opticAsStep', 'proAsStep') are deliberately five explicit one-liners
-- rather than one @AsStep@ class: their input types, constraints and result
-- tensors differ (for example 'proAsStep' changes the input tensor to
-- @Const@), and 'stepAsKnot' goes the other way, hiding a channel in a
-- 'Knot'. Only 'bodyAsStep' has external callers.
--
-- | Bust up a body into a @Step@ by substituting composition for pairing:
-- @commit .> emit@. Emit observes the fresh channel, and the body's channel
-- parameters are preserved in the resulting Step.
bodyAsStep :: (Category arr) => Body t t' old new arr i o -> Step t t' old new arr i o
bodyAsStep (Channel k p) = Step (p . k)

-- | Glue two bodies through their shared @emit .> commit@ boundary. This is
-- an assembly, not 'Category' composition: the outer legs are independent in
-- each input, but categorical identity does not preserve them.
--
-- There is no unit body @Channel id id@ for standard tensors to serve as a
-- categorical identity. In a second body @Body t' t'' middle new arr b c@,
-- committing with @id@ forces @new ~ t' middle b@, while emitting with @id@
-- forces @new ~ t'' new c@; both cannot hold at once for tensors such as
-- @(,)@ and 'Either'. Sliding the middle arrows into emit instead cannot
-- repair this: it merely moves the absorbed leg from commit to emit while
-- leaving the channel-parameter coupling in place. Hiding the middle channel
-- as @SomeChannel@ fixes neither law, so that category packaging is
-- deliberately refused.
--
-- The two factorisations nevertheless have the same fused behaviour:
--
-- >>> let first = Channel (\(n, a) -> show (n + a)) (\s -> (s, length s)) :: Body (,) (,) Int String (->) Int Int
-- >>> let second = Channel (\(s, n) -> odd (length s + n)) (\b -> (b, if b then 'T' else 'F')) :: Body (,) (,) String Bool (->) Int Char
-- >>> let Channel c e = glue first second
-- >>> (c (2, 3), e False)
-- (False,(False,'F'))
--
-- The fused body agrees with the explicit slide of the middle legs; checked
-- in the machine Axioma topic.
glue :: (Category arr) => Body t t' old middle arr a b -> Body t' t'' middle new arr b c -> Body t t'' old new arr a c
glue (Channel c e) (Channel c' e') =
  Channel (c .> e .> c') e'

-- | Bust up a lens into a @Step@ by fanout. Update and echo both receive the
-- old channel; the update output is paired with the viewed @o@, so the fused
-- step keeps @ch'@ and discards the echoed channel.
--
-- >>> let l = Channel (\(c, i) -> c + i) (\c -> (c, c * 2)) :: Lens Int Int (->) Int Int
-- >>> case lensAsStep l of Step f -> f (3, 4 :: Int)
-- (7,6)
lensAsStep ::
  forall arr ch ch' i o.
  (Symmetric (,) arr, OuterSwap (,) arr, Copy (,) arr ch, Discard (,) arr ch) =>
  Lens ch ch' arr i o ->
  Step (,) (,) ch ch' arr i o
lensAsStep (Channel update view) =
  Step
    ( tensor (copy .> tensor id view) id
        .> innerSwap
        .> tensor update id
        .> tensor id (tensor (discard @(,) :: arr ch ()) id .> (unitl @(,) :: arr ((), o) o))
    )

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
data Optic t ch ch' arr i o
  = forall r. Optic (arr ch (t r o)) (arr (t r i) ch')

-- | Bust up an optic into a @Step@: focus on the old channel, swap the output
-- past the input, and rebuild the fresh channel.
--
-- >>> let ob = Optic (\c -> (c, c * 2)) (\(c, i) -> c + i) :: Optic (,) Int Int (->) Int Int
-- >>> case opticAsStep ob of Step f -> f (3, 4 :: Int)
-- (7,6)
opticAsStep :: (Symmetric t arr, OuterSwap t arr) => Optic t ch ch' arr i o -> Step t t ch ch' arr i o
opticAsStep (Optic focus rebuild) = Step (tensor focus id .> innerSwap .> tensor rebuild id)

-- | A serial factorisation with an explicit morphism between old and fresh
-- channels. The output is produced after that navigation.
data Pro t ch ch' arr i o = Pro
  { pre :: arr (t ch i) ch,
    pmap :: arr ch ch',
    post :: arr ch' o
  }

-- | Bust up a @Pro@ by composing its three legs and eliminating the output channel
-- at @Const@.
--
-- >>> let pb = Pro (\(c, i) -> c + i) (* 10) (+ 1) :: Pro (,) Int Int (->) Int Int
-- >>> case proAsStep pb of Step f -> payload (f (3, 4 :: Int))
-- 71
proAsStep :: (ConstInject arr) => Pro t ch ch' arr i o -> Step t Const ch ch' arr i o
proAsStep (Pro a n o) = Step (a .> n .> o .> constIn)

-- | The memoryless @(Const, Const)@ @Channel@ alias: one write leg and one
-- read leg, with no previous channel entering either operation.
--
-- A 'Poles' channel over the unit carrier fuses with 'bodyAsStep'; the
-- @Const@ wrappers are removed at the function boundary:
--
-- >>> let p = Channel (const ()) (const (Const 42)) :: Poles () (->) () Int
-- >>> case bodyAsStep p of Step f -> payload (f (Const ()))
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

-- | List-specialised 'scan'.
--
-- >>> let sumM = Channel (uncurry (+)) (\c -> (c, c)) :: Moore (,) Int (->) Int Int
-- >>> scanM 0 sumM [1,2,3,4]
-- [0,1,3,6,10]
-- >>> scanM 0 sumM []
-- [0]
scanM :: ch -> Moore (,) ch (->) i o -> [i] -> [o]
scanM = scan

-- | Run a list through a Moore machine, observing only post-commit channels.
-- Empty input produces no observations.
--
-- >>> let sumM = Channel (uncurry (+)) (\c -> (c, c)) :: Moore (,) Int (->) Int Int
-- >>> scanM_ 0 sumM [1,2,3,4]
-- [1,3,6,10]
-- >>> scanM_ 0 sumM []
-- []
scanM_ :: ch -> Moore (,) ch (->) i o -> [i] -> [o]
scanM_ ch0 machine = drop 1 . scanM ch0 machine

-- | List-specialised 'fold'.
--
-- >>> let sumM = Channel (uncurry (+)) (\c -> (c, c)) :: Moore (,) Int (->) Int Int
-- >>> foldM 0 sumM [1,2,3,4]
-- 10
-- >>> foldM 0 sumM []
-- 0
foldM :: ch -> Moore (,) ch (->) i o -> [i] -> o
foldM = fold

-- * Runner primitives

-- | Channel map: run a step over a traversable tape, keeping the channel.
--
-- The channel is threaded sequentially through the inputs with
-- 'Data.Traversable.mapAccumL', respecting Step's diagonal 'Category'
-- composition. Tapping @f@ and then @g@ starts @g@ from a fresh seed rather
-- than passing @f@'s final channel; see the module header for the
-- shared-versus-paired caveat.
--
-- >>> let inc = Step (\(c, i) -> (c + i, c + i)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case tape inc of Step f -> f (0, [1,2,3 :: Int])
-- (6,[1,3,6])
tape :: (Traversable f) => Step (,) (,) ch ch (->) i o -> Step (,) (,) ch ch (->) (f i) (f o)
tape (Step f) = Step (uncurry (mapAccumL (curry f)))

-- | Supply a point as the channel: a channel-eliminating seed on the input
-- side. The channel type becomes the tensor unit, @()@ for @(,)@.
--
-- Apply it to a 'seal'-closed tape with function application,
-- @seed c0 (seal (tape step))@, not 'Category' composition, which is
-- diagonal-only for @Step@.
--
-- >>> let inc = Step (\(c, i) -> (c + i, c + i)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case seed 10 inc of Step f -> f ((), 5)
-- (15,15)
seed :: ch -> Step (,) (,) ch ch' (->) i o -> Step (,) (,) () ch' (->) i o
seed c (Step f) = Step (\((), i) -> f (c, i))

-- | Seal the emitted channel at the tensor unit: the one projection that
-- throws the channel away, and the only place the unit reappears after the
-- echo change. The channel type becomes @()@.
--
-- >>> let inc = Step (\(c, i) -> (c + i, c + i)) :: Step (,) (,) Int Int (->) Int Int
-- >>> case seal inc of Step f -> f (3, 4)
-- ((),7)
seal :: Step (,) (,) ch ch' (->) i o -> Step (,) (,) ch () (->) i o
seal (Step f) = Step (\p -> ((), snd (f p)))

-- * Closed runner helpers

-- Plain fused transition of a 'Moore' channel, observing the post-commit
-- channel. Internal to the closed helper steps.
mooreStep :: Moore (,) ch (->) i o -> Step (,) (,) ch ch (->) i o
mooreStep (Channel c e) = Step (\(ch, i) -> let ch' = c (ch, i) in (ch', snd (e ch')))

-- | 'scanM' as a closed @Step@ over lists:
-- @Step (,) (,) () () (->) [i] [o]@, the trivial closed channel.
--
-- Built from the primitives as @seed c0 (seal (tape (mooreStep m)))@ with
-- the initial observation of the seed placed before the post-commit
-- observations, so this agrees with 'scanM'. The seed is observed even on
-- empty input.
--
-- >>> let sumM = Channel (uncurry (+)) (\c -> (c, c)) :: Moore (,) Int (->) Int Int
-- >>> case scanAsStep 0 sumM of Step f -> f ((), [1,2,3])
-- ((),[0,1,3,6])
-- >>> case scanAsStep 0 sumM of Step f -> f ((), [])
-- ((),[0])
scanAsStep :: ch -> Moore (,) ch (->) i o -> Step (,) (,) () () (->) [i] [o]
scanAsStep c0 m@(Channel _ e) =
  Step (\((), is) -> let ((), os) = runTape ((), is) in ((), observe c0 : os))
  where
    observe = snd . e
    Step runTape = seed c0 (seal (tape (mooreStep m)))

-- | 'foldM' as a closed @Step@ over lists:
-- @Step (,) (,) () () (->) [i] o@, the trivial closed channel.
--
-- Runs through the same strict @foldl'@ commit path as 'fold'/'foldM' and
-- adds the single final emit: empty input observes the seed, and non-empty
-- input observes the final commit-produced channel. Each intermediate commit
-- is forced to weak-head normal form, so a bottoming intermediate commit is
-- raised here too and finite input is required, matching 'foldM'.
--
-- >>> let sumM = Channel (uncurry (+)) (\c -> (c, c)) :: Moore (,) Int (->) Int Int
-- >>> case foldAsStep 0 sumM of Step f -> f ((), [1,2,3])
-- ((),6)
-- >>> case foldAsStep 0 sumM of Step f -> f ((), [])
-- ((),0)
foldAsStep :: ch -> Moore (,) ch (->) i o -> Step (,) (,) () () (->) [i] o
foldAsStep c0 m = Step (\((), is) -> ((), fold c0 m is))
