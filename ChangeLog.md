# Revision history for circuits

## 0.3.0.0 — unreleased

A major API consolidation around generic free syntax, explicit traced and
tensor structure, and channel-based machines.

*Syntax and categorical core*

- `Circuit.Syntax` provides the generic `Sig` / `:+:` / `Syntax` substrate,
  `Algebra`, `eval` / `evalInto`, the `Layer` fold tower, and the free-category
  example `Free`.
- `Circuit.Knot` replaces `Circuit.Loop` for the free side: `FreeTrace` is
  inspectable composition/trace syntax, `SigTrace` is its feedback signature,
  `Knot` is the one-loop normal form, and `superpose` plus the `FreeTrace`
  tensor instances live here (Tensor does not import Knot). The module is
  named for its normal form, so `Trace` no longer names a module that does not
  define the `Trace` class.
- `Circuit.Net` is abstract `SMC` syntax extended with bimonoid rows, with
  `widen`, `asFreeTrace`, `daggerSMC`, row constructors (`copyNet`, `discardNet`,
  `mergeNet`, `zeroNet`, `parNet`, `swapNet`), exported `SigPar` / `SigSwap`,
  and structural instances (`Unital`, `Assoc`, `SemiTensor`, `Tensor`,
  `Symmetric`, `Copy`, `Discard`, `Merge`, `Zero`). `daggerNet` is removed
  (universal-only constraint, no usable `Dagger (->)` client).
- `Layer` instances now cover `SMC` (`Law = Symmetric`), `FreeTrace` (`Law =
  Trace`), `Net`, `Knot`, and `Free`; `bind = evalInto`, with `bind unit` up to
  structural unfolding. The nested `Trace t (Knot t arr)` context is relaxed to
  `Strength t arr`.
- `Circuit.Bimonoid` exposes the tensor-generic classes `Copy`, `Discard`,
  `Merge`, and `Zero` (methods `copy`, `discard`, `merge`, `zero`) and the
  tensor-parameterised bundles `CopyDiscard t`, `MergeZero t`, and `Bimonoid t`.
  The `*T`-suffixed names and the pair alias/wrapper layer are gone: the tensor
  is an explicit class parameter (`Copy (,) arr a`, `zero @(,) ()`), or is
  inferred from an argument such as a pair. Dagger uses only the generic
  interlock, with no overlapping or incoherent bimonoid instances. The row
  classes do not require a `Tensor` superclass, preserving arrows with
  explicitly constrained combinators such as `FinRel`.
- `Circuit.Trace` owns the traced ladder `Assoc`, `OuterSwap`, `Strength`, and
  `Trace`, with its `(->)`, `K m`, `K IO` and `Op` instances beside the
  classes (including `Trace These (K m)` for any `Monad m`) — the praxis of
  `Data.Functor`, class and instances together. The draft name
  `Circuit.Traced` and the proposed `Circuit.Feedback` are gone; `Tensor`
  imports `Circuit.Trace` for `Assoc`/`OuterSwap`, and `Circuit.Knot` imports
  `Trace` plus `Tensor` with no cycle. `Circuit.Tensor` provides the `Unital` / `SemiTensor` / `Tensor` /
  `Symmetric` ladder, `Distributive`, `Const` / `ConstInject`, `Bias`, and
  derived swaps. The duplicate pair/either reassociation
  helpers (`reassocL`, `reassocR`, `coassoc`, `coassoc'`), the `Cocartesian`
  and `TheseElim` classes, and the doc-only Either wire helpers (`coseed`,
  `coabsorbL/R`, `coreleaseL/R`) are removed; `Trace.Assoc` is the single
  spelling. `Circuit.Bimonoid` drops the unused `SigCopyDiscard` /
  `SigMergeZero` aliases; `Circuit.Category` drops `Co`; `Syntax` no longer
  exports `Cat2` / `:~>`.
- `Circuit.Category` adds local `K`, `CoK`, `BiK`, `Op`, `State` / `Store`,
  `Comonad`, `Dist`, and `FunctionLike`, with composition and application
  operators. `Circuit.Hyper` generalises hyperfunctions to `HyperA arr`, adds
  the Kleisli operation family, and provides `encode` / `encodeK` bridges.
- `Circuit.Category` also adds a local `Profunctor` class (`dimap`, `lmap`,
  `rmap`) without a `profunctors` dependency. `(->)`, `Step`, `Channel`,
  `Optic`, and `Pro` map only their interface parameters; the generic instances
  lift pure maps through `FunctionLike` and carry them over channel wires with
  `SemiTensor`. Axioma witnesses cover identity, composition, one-sided defaults,
  and the tensor lane laws at branching `K []` as well as functions.

*Machines and public interfaces*

- `Circuit.Channel` consolidates `Channel`, `Step`, `Body`, `Lens`, `Optic`,
  `Pro`, `Moore`, and memoryless `Poles`, with `scan` and `fold` as the whole
  runner surface: the list specialisations `scanM` / `foldM` and the post-only
  `scanM_` were removed as aliases, and `drop 1 . scan` is the post-only
  reading. Initial channels belong to runners or upstream channels; empty
  scans emit the initial observation. `Body`, `Lens` and `Moore` name channel
  specialisations in `ch`/`ch'` order (no temporal `old`/`new`), with
  `Moore (,) ch = Lens ch ch` by definition; the docs lead with `Channel` and
  document channel reindexing (`channelMap`, a `φ`/`ψ` retraction pair, not a
  `Functor` instance) and `tape` (a `Traversable f` function on the taped
  input, fused-only, not a `Traversable` instance of `Channel`) without
  exporting either. `tape`'s docs carry the normal form: a step is a `State`
  action, so `mapAccumL` or `traverse` in `State` is the industry spelling,
  witnessed in `circuits-examples` as `example-turtles`.
- `Circuit.Channel` exports `fuse` (`Body` to `Step`, `emit . commit`) and its
  two padding sections: `padIn` pads the input lane into the channel and
  `padOut` the output lane (so `fuse` is surjective but not injective, and what
  a step may lack is a channel-preserving factorisation, not a body). `glue`'s
  square,
  `fuse (glue b1 b2) = fuse b1 .> fuse b2`, is Haddock theory. The other
  corners (`lensAsStep`, `opticAsStep`, `proAsStep`, `stepAsKnot`), the lane
  swap, and the closed `scan`/`fold` steps moved into the axioma app as
  local witnesses; `Mealy` is gone as an alias (a fused `Step` at `(,)` is a
  Mealy machine) and the doc says so. `seedChannel` / `sealChannel` state the
  runner primitives on `Channel` at the `prei` and `posto` slots, with `seed` /
  `seal` as their `Step` corollaries. `circuits-axioma -- machine` witnesses
  non-boolean fused/separated, old/fresh observation, productive/unproductive
  feedback, Step/Knot trace, and effectful `K IO` behaviour.
- `Step` and `Channel` gain `Functor`, `Foldable` and `Traversable` in the
  observation `o`. The instances act through the arrow's result and the emitted
  tensor, so the first exists wherever those are functors and the last two only
  where they are containers; `fmap` leaves commit and the emitted channel alone.
  `Const` gains the payload `Functor`/`Foldable`/`Traversable` instances that
  the `Poles` corner needs. The `tape` operator is unchanged and remains the
  input-side traversal, distinct from output `traverse`.
- `Circuit.Category` gains the interface objects `Uniform i o` (positions
  `o`, directions `i`), `Pos` / `Dir`, and the Day-× `Dirichlet` product
  `Dirichlet (Uniform i o) (Uniform j p) = Uniform (i, j) (o, p)`; the
  separate `Circuit.Uniform` module and its `Eval` / `At` functor are gone.
  The Poly grammar and the `Mono`, `MonoI`, `PTensor`, `tensorMono` and
  `MooreP` names are gone.
- Function-corner lens helpers `lens` / `uniformLens` / `applyLens` /
  `composeLens` move into `Circuit.Channel` and keep Channel's `ch ch' i o`
  order: `Lens s t (->) i o` is an update `(s, i) -> t` and a view
  `s -> ((), o)`.
- The linear-logic fragment is demoted: `Circuit.Linear` (with its axioms and
  the `linear` topic) is removed, and the `Bot` type family moves to
  `Circuit.Tensor` where `circuits-chu` instantiates it. The module is
  archived at `storage/coffee-cards/circuits-linear-ambition.md`.
  `Circuit.Shared` adds scheduled shared-channel fusion and receipt
  transcripts.
- `Circuit.Uncons` provides coinductive `Stream` and the `Uncons`, `Cons`, and
  `Snoc` classes. `Circuit.Post` provides generic posts, open-post replies,
  ancestry, and stamp-polymorphic post graphs (`PostGraph stamp name p`,
  generic `insertPost`/`fromPosts`, `nextStamp` for `Natural` graphs).
  `deliversTo` moved to free-agent; `Circuit.Pullback` moved to
  circuits-diff as `Circuit.Diff.Pullback`. Post graphs keep set semantics and
  canonicalise relations (duplicates collapse, sorted on `toPosts`).

*Removals and migration*

- `Circuit.Post` (the post/name provenance graph, `PostGraph` set semantics,
  open-post replies) moves to the `bus` package as `Bus.Post` (`node :: Maybe
  stamp`, `unStamped`/`stamp`/`restamp`, and the dense `Store`). The `post`
  Axioma topic is retired with the module; its two finite-enumeration rows
  moved to a new `enum` topic, and `containers` leaves the library dependency
  set.
- `Post` no longer carries a separate `channel` field or `mkChannelPost`
  constructor. Seat and channel subscriptions are audience names in `to`;
  `deliversTo` (audience intersection) lives in free-agent.
- `Circuit.Axioma.Test` is now a small oracle kit: `Axiom` is one record
  (`axiomName`, `axiomClaim`, `axiomCheck :: IO Bool`), with `axiom` for
  extensional equations, `assert` and `assertIO` helpers, one `runAxiom`
  runner, and `printCircle`. An empty witness list fails the check instead of
  passing vacuously. `Verdict`/`renderVerdict`, the `Assert` constructor split,
  `Group` and its helpers, `Verbosity`/`checkV`/`checkAxiom`, `Topics`/
  `runAxioma`/CLI parsing, the layered pure/IO runner and `stdout`/`silent`
  plumbing are removed. Topic dispatch, rendering and CLI parsing live in the
  executables; `enumFunctions`, `enumCartesian`, `allBoolFns`, `pairBoolFns`,
  `pairDoubleFns` and `approx` moved to the client packages that use them
  (names and the corrected empty-domain contract preserved).
- Removed exposed modules: `Circuit.Algebra`, `Circuit.Dagger`,
  `Circuit.Discrete`, `Circuit.Ends`, `Circuit.Free`, `Circuit.Layer`,
  `Circuit.Loop`, `Circuit.Span`, and `Circuit.Sym`. The old standalone free/layer
  representations are replaced by the `Syntax` / `Trace` / `Net` families.
- The `Ends` / `Out` / `In`, box, queue, `openSTM`, and `openIO` APIs and the
  `Circuit.Discrete` discharge operators have no same-named core replacement.
- `Net` no longer exports its constructors; `enrich` and `sift` are removed.
  Dagger naming is now `dagger` and `daggerSMC`. Hyper no longer
  exports `encodeFree`, `flatten`, `encodeEither`, or `runEither`; the
  function-category constant constructor is `baseHyper`.
- `Circuit.Category.(<|)`, `Circuit.Tensor.Braided`, `Action`, `ambient`, and
  `ambientBy` are removed. Symmetric and traced structure now use the current
  Tensor/Trace classes.
- Removed the `Circuit` re-export module and its exposed-module entry. Import
  owning modules explicitly (`Circuit.Category`, `Circuit.Channel`,
  `Circuit.Syntax`, `Circuit.Trace`, `Circuit.Knot`, `Circuit.Net`,
  `Circuit.Hyper`, and so on); the readme and `SKILL.md` carry the current
  import snippets and account. The former tutorial's canonical executable
  anchors now live in the owning module Haddocks (counter, bare Step, and
  Poles in `Circuit.Channel`; lazy/Either/These trace in `Circuit.Trace`;
  widen/run in `Circuit.Net`; encode/observe in `Circuit.Hyper`).

*Documentation*

- The public readme and `SKILL.md` cold start use explicit `Circuit.*` module
  imports and point at `CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, and
  `SECURITY.md`. Mermaid sources and rendered SVGs live under
  `docs/diagrams/`; `scripts/verify-examples.sh` compiles and runs the
  canonical readme/SKILL examples. Both remain in the repository:
  `other/circuits-dev.md` is an optional dated onboarding/design companion;
  the historical `docs/mono-decision.md` was archived out of the package.

*Verification and dependencies*

- The `Circuit.Axioma.Test` oracle kit is a small public surface used by the
  `circuits-axioma` executable and downstream oracle executables; each
  executable owns its CLI dispatcher and printing. `circuits-axioma` provides
  `all` and 17 topics (the Pullback topic moved to circuits-diff), with no
  verbosity modes. The CLI parser uses only `base` (no
  `optparse-applicative`).
- The library requires `base >=4.20`, `containers`, and `these`; the 0.2
  dependencies on `profunctors` and `stm` are gone.

## 0.2.0.0 — 2026-07-20

Total revamp of the API around a single normal-form GADT and a clearer
separation between syntax and semantics.

*New core vocabulary*

- `Circuit.Loop.Loop t arr a b` is the free traced monoidal category in
  normal form: either `Lift` (a base arrow) or `Knot` (a feedback loop).
  Composition fuses via the `Category` instance, so every value has at most
  one `Knot` at the top.
- `Circuit.Free.Free` is the free category (`Lift`, `Compose`).
- `Circuit.Sym.Sym` is the free symmetric monoidal category (`Lift`,
  `Compose`, `Par`, `Swap`).
- `Circuit.Net.Net` is the free traced PROP with a bimonoid: `Lift`,
  `Compose`, `Par`, `Swap`, `Knot`, `Copy`, `Discard`, `Plus`, `Zero`.
  Wiring stays inspectable for `transpose`, metering, and fusion.
- `Circuit.Hyper.Hyper` is the final coinductive encoding; `encode` and
  `observe` move between `Loop` and `Hyper`.

*Semantics split across two tracks*

- Structural semantics: `Circuit.Category.Category` → `Circuit.Traced.Channel`
  → `Circuit.Traced.Strength` → `Circuit.Traced.Traced`.
- Functorial semantics: `Circuit.Category.Category` → `Circuit.Tensor.Tensor`
  → `Circuit.Tensor.Action`.

*Layer tower*

- `Circuit.Layer.Layer` unifies the free-forgetful folds: `unit`, `run`,
  `bind`, `lower`. `Law`, `Run`, and `Bind` associated types capture what
  each layer needs from its target and source categories.

*Ends, boxes, and queues*

- `Circuit.Ends` replaces the old `Circuit.Box` and `Circuit.Queue` modules.
  Companion/conjoint ends (`Out`, `In`), matched `Ends`, `box`,
  `boxAsymmetric`, `Queue` strategies, `openSTM`, and `openIO` all live here.

*Dagger and bimonoid*

- `Circuit.Dagger` consolidates `CopyDiscard`, `MergeZero`, `Bimonoid`,
  `Dagger`, and `transpose`.

*À-la-carte syntax*

- `Circuit.Fragment` provides compositional signatures (`SigCompose`,
  `SigKnot`, `SigPar`, `SigSwap`, `SigBimonoid`) and direct GADT ↔ syntax
  isomorphisms (`algLoop`, `runAlgLoop`, `algNet`, `runAlgNet`).

*Operators*

- Forward composition is `(.>)`; backward composition is `(.)` from
  `Control.Category`.
- Forward/backward application operators `(|>)` and `(<|)` live in
  `Circuit.Category`.

*Removed*

- `Circuit.Trace` / `Circuit` GADT name retired to `Circuit.Loop`.
- `Circuit.Strength`, `Circuit.Monoidal`, `Circuit.Classes`,
  `Circuit.Adjunction`, `Circuit.Signature`, `Circuit.Box`, `Circuit.Queue`,
  `Circuit.Loopd`, and `Circuit.Dup` are gone; their contents are merged or
  renamed as above.
- `cellIO`, `openCollectSTM`, `openCollectIO`, `openBatchSTM`,
  `openBatchMaybeSTM`, `freeToMon`, `monTranspose`, `AlgSymKnot`,
  `loopToSymKnot`, and the old `traceToAlg` / `algToTrace` names are removed.
  Helpers that are not core API moved to `circuits-examples`.
- The `signature-tests` Cabal test suite is removed; verification is via
  `cabal-docspec` and `cabal check`.

*Examples and companion libraries*

- Example cards moved to the separate `circuits-examples` repository.
- `Circuit.AD` moved to the `circuits-ad` package.
