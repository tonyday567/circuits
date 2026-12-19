# Revision history for circuits

## 0.3.0.0 — unreleased

A major API consolidation around generic free syntax, explicit traced and
tensor structure, and channel-based machines.

*Syntax and categorical core*

- `Circuit.Syntax` provides the generic `Sig` / `:+:` / `Syntax` substrate,
  `Algebra`, `eval` / `evalInto`, the `Layer` fold tower, and the free-category
  example `Free`.
- `Circuit.Trace` replaces `Circuit.Loop`: `FreeTrace` is inspectable
  composition/trace syntax, `SigTrace` is its feedback signature, and `Knot` is
  the separate one-loop normal form.
- `Circuit.Net` is abstract `SMC` syntax extended with bimonoid rows, with
  `widen`, `melt`, `daggerNet`, `daggerSMC`, and exported `SigPar` / `SigSwap`.
- `Circuit.Bimonoid` makes `CopyT`, `DiscardT`, `MergeT`, and `ZeroT` the sole
  dictionaries. The `Copy`, `Discard`, `Merge`, `Zero`, and `Bimonoid` pair API
  is derived at `(,)`; `BimonoidT` remains a class for `daggerNet`'s quantified
  constraint. Dagger uses only the generic interlock, with no overlapping or
  incoherent bimonoid instances. The row classes do not require a `Tensor`
  superclass, preserving arrows with explicitly constrained combinators such
  as `FinRel`.
- `Circuit.Traced` owns `Assoc`, `OuterSwap`, `Strength`, and `Trace`.
  `Circuit.Tensor` provides the `Unital` / `SemiTensor` / `Tensor` /
  `Symmetric` ladder, distributive and cocartesian structure, `Const`, `Bias`,
  derived swaps, and `superpose`.
- `Circuit.Category` adds local `K`, `CoK`, `BiK`, `Op`, `State` / `Store`,
  `Comonad`, `Dist`, and `FunctionLike`, with composition and application
  operators. `Circuit.Hyper` generalises hyperfunctions to `HyperA arr`, adds
  the Kleisli operation family, and provides `encode` / `encodeK` bridges.

*Machines and public interfaces*

- `Circuit.Channel` consolidates `Channel`, `Step`, `Body`, `Lens`, `Optic`,
  `Pro`, `Mealy`, `Moore`, and memoryless `Poles`, with step conversions and
  `scan` / `fold` / `scanM` / `foldM`. Initial channels belong to runners or
  upstream channels; empty scans emit the initial observation.
- `Circuit.Poly` is reduced to the monomial interface core: `Mono i o`
  (positions `o`, directions `i`), the derived Dirichlet product
  `PTensor (Mono i o) (Mono j p) = Mono (i, j) (o, p)`, monomial `Eval`,
  `MooreP` round trips, cells, and pair-based `Lens` / `lens` /
  `uniformLens` / `applyLens` / `composeLens`. The promoted grammar
  (`Y`, `Konst`, `Exp`, `Sum`, `Prod`, `Comp`), flat `Dir`, `Netlist`,
  `Prism`, `ParT`/`CompT`, and the `Morphism` GADT with `runMorphism` are
  parked; the `Either Void` and `((),)` encodings are gone, so
  `Dir (Mono i o) = i` and `Pos (Mono i o) = o`.
- `Circuit.Linear` adds `Par` / `Bot`, affine distributors and `mix`, the
  internal-hom `Hom` / `HomT` with `curryH` / `uncurryH` and explicit
  `evalLinear`, and the exponential/bang families. `Circuit.Shared` adds
  scheduled shared-channel fusion, transcripts, `Stamped`, and `SharedTrace` syntax.
- `Circuit.Uncons` provides coinductive `Stream` and the `Uncons`, `Cons`, and
  `Snoc` classes. `Circuit.Pullback` provides cotangent maps; `Circuit.Post` provides generic
  posts, ancestry, logs, inboxes, and delivery.

*Removals and migration*

- `Post` no longer carries a separate `channel` field or `mkChannelPost`
  constructor. Seat and channel subscriptions are audience names in `to`, and
  `deliversTo` is audience intersection for every post.
- Removed exposed modules: `Circuit.Algebra`, `Circuit.Dagger`,
  `Circuit.Discrete`, `Circuit.Ends`, `Circuit.Free`, `Circuit.Layer`,
  `Circuit.Loop`, `Circuit.Span`, and `Circuit.Sym`. The old standalone free/layer
  representations are replaced by the `Syntax` / `Trace` / `Net` families.
- The `Ends` / `Out` / `In`, box, queue, `openSTM`, and `openIO` APIs and the
  `Circuit.Discrete` discharge operators have no same-named core replacement.
- `Net` no longer exports its constructors; `enrich` and `sift` are removed.
  Dagger naming is now `dagger`, `daggerNet`, and `daggerSMC`. Hyper no longer
  exports `encodeFree`, `flatten`, `encodeEither`, or `runEither`; the
  function-category constant constructor is `baseHyper`.
- `Circuit.Poly` removes `morphAt`, `parT`, and the value-level composition
  unitors/associators. Use `ParT`, `CompUnit*`, and `CompAssoc*` through
  `runMorphism`; `nestedToComp` / `compToNested` and the tensor unitors remain.
- `Circuit.Category.(<|)`, `Circuit.Tensor.Braided`, `Action`, `ambient`, and
  `ambientBy` are removed. Symmetric and traced structure now use the current
  Tensor/Traced classes.

*Verification and dependencies*

- The public `Circuit.Axioma.Test` assertion/group/finite-enumeration kit and
  `circuits-axioma` executable are new. The dispatcher provides `all`, 16
  topics, and package/topic/axioms verbosity.
- The library requires `base >=4.20`, `containers`, and `these`; the 0.2
  dependencies on `profunctors` and `stm` are gone. The executable additionally
  uses `optparse-applicative`.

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
