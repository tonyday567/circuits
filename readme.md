<p align="center"><strong>⟴ circuits</strong></p>

`circuits` makes the open two-lane **channel** the organising account of
circuits:

```haskell
arr (t ch i) (t' ch' o)
```

One lane carries the pre/post channel `ch`/`ch'`; the other carries the
input/output interface `i`/`o`. The body is open: seeding, observation,
elimination, feedback, and tape iteration belong to packagings and runners. You
bring the base arrow and choose the tensor, so the same structural account
covers plain functions, Kleisli effects, iteration, and lazy dataflow.

![Open two-lane channel: interface and channel lanes through one open body](docs/diagrams/channel-two-lane.svg)

The representations name what they preserve:

- `Channel` is the separated form with independent `commit` and `emit` legs.
- `Step` is the fused form of the same body; at `(,)` it is a Mealy machine.
- `Moore` is the recurrent separated `Channel` alias; `Poles` is the
  memoryless `(Const, Const)` `Channel` alias.
- `Body` is the diagonal open-transition alias; `Lens` is its off-diagonal
  alias and hosts the function-corner `lens`/`uniformLens`/`applyLens`/
  `composeLens` helpers.
- `Knot` hides the feedback channel existentially; `Net` and `FreeTrace`
  keep static wiring inspectable; `Hyper` is the final continuation encoding.

![Separated, fused, hidden, and static representations](docs/diagrams/representations.svg)

Fused and separated channels share the body and structural wiring; separated
additionally exposes its legs. Hiding changes capabilities: once `Knot` hides
a channel, an external runner cannot seed or observe it. Hiding a diagonal
`Step` is `Knot` of its arrow — total and lossless at the body level, with no
general inverse.

## Install and import

Add `circuits` to your package's `build-depends`. The library is tested with
GHC 9.10, 9.12, and 9.14; its dependencies are `base`, `containers`, and
`these`.

From a checkout, start `cabal repl`, then:

```haskell
import Prelude hiding (id, (.))
import Circuit.Bimonoid (Copy (..), Dagger (..), Discard (..), Merge (..), Zero (..), dagger)
import Circuit.Category (id, (.), (.>))
import Circuit.Channel (Channel (..), Moore, Step (..), fold, scan)
import Circuit.Hyper (Hyper, HyperA (..), encode, observe, runHyper)
import Circuit.Net (Net, copyNet, asFreeTrace, mergeNet, parNet)
import Circuit.Shared (Pick (..), Schedule (..), Shared (..))
import Circuit.Syntax (Layer (..), Syntax (Lift), eval)
import Circuit.Tensor (Bias (..), SemiTensor (tensor), Symmetric (braid), innerSwap)
import Circuit.Knot (FreeTrace, Knot (..))
import Circuit.Trace (assoc', outerSwap, trace)
```

The owning modules use the library's own category operations, hence the
hidden Prelude names.

## Example ladder

The ladder starts in the plain function/pair corner and adds one layer at a
time. Every step is a complete runnable snippet; `scripts/verify-examples.sh`
checks all six.

### 1. Pure functions as machines: `Step` and `Moore`

A pure transition becomes a `Moore` (separated legs) or a `Step` (the fused
form, a Mealy machine at `(,)`) without changing the underlying function:

```haskell
let counter = Channel (\(n, i) -> n + i) (\n -> (n, n)) :: Moore (,) Int (->) Int Int
scan 0 counter [1,2,3]
-- [0,1,3,6]
fold 0 counter [1,2,3]
-- 6
```

The `0` belongs to the runner, not the machine. `scan` returns the initial
observation followed by every post-commit observation, while `fold` returns
only the final one; on an empty tape they return `[0]` and `0`. Both run over
any `Foldable` tape, and dropping the seed observation is `drop 1 . scan`.

### 2. The same body as a `Knot`: feedback without a seed

The recent-window body shows what changes when feedback replaces the tape:

```haskell
let win (ns, i) = (i : ns, take 3 (i : ns))
let window = Channel (\(ns, i) -> i : ns) (\ns -> (ns, take 3 ns)) :: Moore (,) [Int] (->) Int [Int]
scan [] window [1,2,3,4]
-- [[],[1],[2,1],[3,2,1],[4,3,2]]
trace win 7
-- [7,7,7]
run (Knot win) 7
-- [7,7,7]
```

What moved: the seed and input tape moved to the runner in stage 1; here
`trace`/`Knot` tie the channel as a lazy recursive value and supply neither.
What is lost: an external runner can no longer seed or observe the hidden
channel. At `(,)` the feedback value must be produced lazily, so the body must
emit a constructor before demanding the recursive channel; `Either` instead
iterates (`Left` continues, `Right` exits) and `These` uses `This` to continue
with `That`/`These` exiting. `Knot` is the one-knot normal form: composition
fuses two knots into one, hiding a step's channel is `Knot` of its arrow
(total and lossless at the body level), and there is no general inverse.

### 3. The same wiring, inspectable: `FreeTrace` and `Net`

Turning the same window feedback into `FreeTrace` keeps the `Lift` and
`SigTrace` nodes visible; a `Net` fan-in pipeline keeps the structural rows
visible instead:

```haskell
let winTrace = trace (Lift win) :: FreeTrace (,) (->) Int [Int]
eval winTrace 7
-- [7,7,7]
let netFanIn = copyNet .> parNet (Lift (+1)) (Lift (*2)) .> mergeNet :: Net (,) (->) Int Int
run netFanIn 5
-- 16
eval (asFreeTrace netFanIn) 5
-- 16
```

`FreeTrace` preserves inspectable `Lift`, composition and trace syntax; `eval`
folds it to its base arrow and `evalInto` to another target. `Net` is the free
symmetric-monoidal category with bimonoid rows (`copy`, `discard`, `merge`,
`zero`, plus parallel composition and swap); it has no feedback constructor,
and its structural class instances and row constructors (`copyNet`,
`discardNet`, `mergeNet`, `zeroNet`, `parNet`, `swapNet`) lift the base
arrow. `widen` injects an `SMC` circuit into `Net`, while `asFreeTrace` projects
`Net` into `FreeTrace`, turning structural rows into opaque `Lift` arrows; for
a concrete `Net` term `n`, `run n == eval (asFreeTrace n)`. The `Trace` constraint on
`asFreeTrace` comes from the `FreeTrace` evaluation context even when the term has no
feedback; a cross-tensor `Net w -> FreeTrace t` spelling is deliberately not
restored.

### 4. Dagger and bimonoid rows

The tensor-generic bimonoid classes add copy/discard and merge/zero rows, and
`Dagger` pairs a forward arrow with a backward one:

```haskell
merge (copy (5 :: Int) :: (Int, Int))
-- 10
discard @(,) (5 :: Int)
-- ()
zero @(,) () :: Int
-- 0
let d = Dagger (+1) (subtract 1) :: Dagger (->) Int Int
front d 5
-- 6
back d 6
-- 5
front (dagger d) 6
-- 5
```

`Copy`/`Discard`/`Merge`/`Zero` are tensor-generic: the tensor is an explicit
class parameter, inferred from a pair when the payload carries it (`copy`,
`merge`) or supplied with a type application when it does not (`discard @(,)`,
`zero @(,)`). `Dagger` runs the forward leg forward and the backward leg
backward; `dagger` swaps the two directions. The generic interlock dualises
copy to merge and discard to zero, and `daggerSMC` mirrors an `SMC` term so
`widen . daggerSMC` mirrors it inside `Net`. Numeric carriers use addition and
zero; floating-point addition is only approximately associative.

### 5. Shared medium: one channel, a schedule

`Shared.sharedBy` threads one carrier through two bodies and lets a `Schedule`
choose which side advances at each step:

```haskell
let l = (\(s, a) -> (s + a, "f")) :: (Int, Int) -> (Int, String)
let r = (\(s, c) -> (s * c, "g")) :: (Int, Int) -> (Int, String)
let leftFirst = Schedule (\s -> (s, Both LeftFirst))
let rightFirst = Schedule (\s -> (s, Both RightFirst))
sharedBy leftFirst l r (1, (2, 3))
-- (9,These "f" "g")
sharedBy rightFirst l r (1, (2, 3))
-- (5,These "f" "g")
```

One shared state is threaded through both bodies. `PickL`/`PickR` advance one
side and emit `This`/`That`; `Both LeftFirst` and `Both RightFirst` advance
both in the chosen order and emit `These`. The two orders differ exactly when
the bodies do not commute on the shared channel. This is operational shared
medium, not the symmetric-monoidal product: `Circuit.Knot.superpose` keeps
channels independent (`⊗`), whereas `sharedBy` interleaves two bodies on one
carrier and its laws are schedule-relative (premonoidal centrality).

### 6. `Hyper`: the final encoding

```haskell
observe (encode (Lift (+1) :: FreeTrace (,) (->) Int Int)) 41
-- 42
runHyper (HyperA (\_ -> 42 :: Int) :: Hyper Int Int)
-- 42
```

`Hyper` (`HyperA (->)`) is the final continuation encoding: a value is
determined by how it invokes a continuation that can itself produce its input.
`encode` maps function-based `FreeTrace` into `Hyper`, `observe` extracts a
function, and `observe . encode = eval`. `runHyper` eliminates a self-reference
`Hyper a a`; it is a compact boundary statement, not a universal `Layer`
runner.

## The pleasure of small functions

The structural vocabulary is deliberately concrete. `tensor` runs two arrows
on separate wires, `braid` swaps a pair, `outerSwap` exchanges the outer
positions of a nested tensor, and `innerSwap` exchanges the inner ones:

```haskell
braid (3, 4) :: (Int, Int)
-- (4,3)
outerSwap (1, (2, 3)) :: (Int, (Int, Int))
-- (2,(1,3))
innerSwap ((1, 2), 3 :: Int) :: ((Int, Int), Int)
-- ((1,3),2)
```

`innerSwap` is not a new primitive obligation: it is just
`braid .> outerSwap .> assoc'`. These small maps do most of the wiring work in
feedback, optics, and parallel composition.

## Glossary and name map

Core representations:

- `Channel` (`Circuit.Channel`) — the separated two-leg body: `commit ::
  arr (t prei i) posti` and `emit :: arr preo (t' posto o)` with independent
  positions and no order imposed between them.
- `Step` (`Circuit.Channel`) — the fused two-lane arrow `arr (t ch i) (t' ch'
  o)`; at `(,)`/`(->)` it is `(ch, i) -> (ch', o)`, a Mealy machine. Its
  diagonal `Category` composes on one shared channel. Both `Step` and
  `Channel` are `Functor` in the observation `o`: `fmap` moves the output only,
  never commit, `ch'`, or the input lane. `Foldable`/`Traversable` follow where
  the arrow's result and the emitted tensor are containers; `tape` is the
  separate input-side traversal.
- `Body` (`Circuit.Channel`) — the diagonal `Channel` alias where commit
  produces the fresh channel that emit consumes and returns; `fuse = emit .
  commit` is the one exported body-to-step conversion. It is a retraction:
  `padIn` pads any step's input lane into a body whose fresh channel is the
  whole input, and `padOut` does the same for the output lane, so `fuse` is
  surjective but not injective — what a step can lack is a channel-preserving
  factorisation, not a body.
  Bodies assemble through their shared emit/commit boundary (`glue`), and the
  square `fuse (glue b1 b2) = fuse b1 .> fuse b2` is theory kept with its
  witnesses in the axioma app.
- `Lens` (`Circuit.Channel`) — the off-diagonal `Channel` alias: `update ::
  (ch, i) -> ch'` and echo `emit :: ch -> (ch, o)` with `view = snd . emit`.
  `lens`, `uniformLens`, `applyLens`, `composeLens`, `idLens` and
  `asVanLaarhoven` are the function-corner helpers. Busting a lens up into a
  step is a fanout that reads the old channel; it is an axioma witness, not
  exported API.
- `Moore` (`Circuit.Channel`) — the recurrent separated alias
  `Channel t (,) ch ch ch ch arr i o`: commit is `(ch, i) -> ch`, emit echoes
  `ch` beside the observation, so `Moore (,) ch = Lens ch ch` by definition
  (the Moore discipline belongs to the `Body` factorisation), and
  `scan`/`fold` run it. `seal` is the one projection back to the unit.
  `Poles` is the memoryless
  `(Const, Const)` channel alias (one write leg and one read leg).
- `Optic` / `Pro` (`Circuit.Channel`) — two factorisations of a `Step`:
  `Optic` hides an existential residual `r` (`focus` produces `(r, o)`,
  `rebuild` consumes `(r, i)`), while `Pro` names the serial navigation `pre
  :: arr (t ch i) ch`, `pmap :: arr ch ch'`, `post :: arr ch' o` and cuts the
  output channel at `Const`.

Syntax, wiring and feedback:

- `Knot` (`Circuit.Knot`) — the module is named for this normal form; the
  ladder it spends is `Circuit.Trace`. One-loop normal form, either
  `Arr (arr a b)` or
  `Knot (arr (t s a) (t s b))` with an existential channel `s`. Composition
  fuses two knots into one; the channel is hidden, so no external runner can
  seed or observe it; hiding a diagonal `Step` is `Knot` of its arrow —
  total and lossless at the body level, with no general inverse.
- `FreeTrace` (`Circuit.Knot`) — `Syntax (SigCompose :+: SigTrace t) arr`:
  inspectable `Lift`, sequential composition and trace tree; `eval` folds to
  the base arrow and `evalInto` to another target. Its `Layer` law is `Trace`.
- `SMC` (`Circuit.Net`) — `Syntax (SigCompose :+: SigPar w :+: SigSwap w) arr`:
  the free symmetric monoidal category over wiring tensor `w`. `widen` injects
  an `SMC` circuit into `Net` (the name records signature-sum widening).
- `Net` (`Circuit.Net`) — the free symmetric monoidal category with bimonoid
  rows (parallel composition, swap, copy, discard, merge, zero); no feedback
  constructor. Structural classes are lifted from the base arrow and smart
  constructors spell the rows. `asFreeTrace` projects structural rows into
  `FreeTrace` as opaque `Lift` arrows; it is a change of syntax layer, not an
  evaluation, and `run n == eval (asFreeTrace n)`.
- `Trace` (`Circuit.Trace`) — the traced ladder `Assoc → OuterSwap →
  Strength → Trace` and its instances: `trace :: arr (t a b) (t a c) -> arr b
  c` over a `Strength t arr` base, a lazy knot at `(,)`, iteration at
  `Either`, and residual-carrying feedback at `These`. The `K m` instances
  cover `Either` and `These`, and `Op arr` gets the co-trace.
- `Layer` (`Circuit.Syntax`) — the free-layer fold vocabulary `unit` / `run` /
  `bind` with associated `Law` and `Bind` constraints; instances are `Free`,
  `Knot`, `SMC`, `Net`, and `FreeTrace`.
- `Shared` / `Schedule` (`Circuit.Shared`) — shared-medium fusion
  `sharedBy :: Schedule s -> arr (t s a) (t s b) -> arr (t s c) (t s d) -> arr
  (t s (t a c)) (t s (These b d))`, with `PickL`/`PickR`/`Both bias`; the
  operational one-carrier counterpart to independent `superpose`.
- `Hyper` (`Circuit.Hyper`) — the final continuation encoding `HyperA arr a b
  = HyperA { invoke :: arr (HyperA arr b a) b }`; `Hyper = HyperA (->)`.
  `encode` bridges function-based `FreeTrace`, `observe` extracts a function,
  and `runHyper`/`runHyperK` eliminate self-reference.

## Type applications and constrained entry points

The tensors and base arrows are parameters, and a few names have result-only
types where GHC cannot infer them:

- `copy` and `merge` carry the tensor in a payload pair, so `copy (5 :: Int)
  :: (Int, Int)` and `merge (1, 2) :: Int` infer `(,)`. `discard` and `zero`
  mention `Unit t`, a non-injective type family, so give the tensor:
  `discard @(,) (5 :: Int)` and `zero @(,) () :: Int`.
- Pin the tensor and base arrow when constructing free terms, for example
  `trace (Lift win) :: FreeTrace (,) (->) Int [Int]`, `copyNet :: Net (,) (->)
  Int (Int, Int)`, or `Knot ... :: Knot Either (->) Int Int`.
- `scan` and `fold` are deliberately specialised to the function/pair corner
  (`Moore (,) ch (->)`); the closed `Step (,) (,) () () (->)` forms of `scan`
  and `fold` are axioma assemblies, not API. `tape` is `Traversable`-generic but still fixes
  `Step (,) (,) ch ch (->)`; `seed` and `seal` close the channel at the unit
  `()`, with `seedChannel` and `sealChannel` as the body-level primitives on
  the pre-channel and emitted-channel slots. For Kleisli or `Either` starts,
  use the `K m` instances and `trace` at `Either`/`These` directly. No extra
  monomorphic aliases were added for these corners.

## Layer folds and the `bind unit` caveat

Every `Layer` (`Free`, `Knot`, `SMC`, `Net`, `FreeTrace`) exposes:

```haskell
unit :: arr x y -> f arr x y
run  = bind id
bind :: (forall x y. arr x y -> arr' x y) -> f arr a b -> arr' a b
```

The generic laws are `bind h . unit = h` (beta) and `bind unit = id` (eta).
Eta holds for the structural-row-free case and only up to structural
unfolding for layers with structural rows: folding `SMC`, `Net`, or
`FreeTrace` turns syntax rows into target operations or `Lift`s rather than
preserving the tree. It still agrees by value:

```haskell
let netCopy = copyNet :: Net (,) (->) Int (Int, Int)
run netCopy 5
-- (5,5)
run (bind unit netCopy :: Net (,) (->) Int (Int, Int)) 5
-- (5,5)
```

For `Net`, `bind h` interprets the bimonoid generators through the source
arrow's dictionaries; that fold is the free-PROP fold when `h` is a bimonoid
homomorphism (automatic for the generator embedding).

## Peripheral vocabulary and client ecosystems

`Circuit.Post` and `Circuit.Uncons` are supporting vocabulary rather than
core circuit structure (the interface vocabulary `Uniform`, `Pos`, `Dir` and
`Dirichlet` lives in `Circuit.Category` beside the category and comonad
names):

- `Circuit.Post` is the post/name provenance graph (authorship, routing,
  claimed ancestry, duplicate-tolerant set relations). It serves the bus and
  thread ecosystem and has its own Axioma topic; it is not a channel
  representation.
- `Circuit.Uncons` is a neutral token-stream observation/construction
  interface (`Uncons`, `Cons`, `Snoc`, `Stream`, `These` boundaries) for
  parsers, logs, and inboxes; it is independent of `Channel` runners and has
  an Axioma topic of its own.

## Keep exploring

`Circuit.Axioma.Test` is the small public oracle kit for the `circuits-axioma`
executable and downstream oracle executables: `Axiom` carries `axiomName`,
`axiomClaim`, and an `IO Bool` check, with `axiom` / `assert` / `assertIO`
helpers, one `runAxiom` runner, and `printCircle`. Each executable owns its
topic dispatch, rendering and CLI parsing; finite enumeration helpers live with
their clients.

The source Haddock contains executable examples and the design notes behind
each boundary. [SKILL.md](SKILL.md) is the canonical agent cold start,
including the verification commands and the same entry vocabulary in brief.
[other/circuits-dev.md](other/circuits-dev.md) is the dated optional
practice/design companion: it defers to the ladder and glossary above rather
than restating them. Diagram sources and renders live in
[docs/diagrams](docs/diagrams/).

Companion repositories include
[circuits-examples](https://github.com/tonyday567/circuits-examples) for longer
walkthroughs,
[circuits-rel](https://github.com/tonyday567/circuits-rel) for finite-relation
semantics,
[circuits-parser](https://github.com/tonyday567/circuits-parser) for parser
combinators,
[circuits-diff](https://github.com/tonyday567/circuits-diff) for reverse-mode
automatic differentiation, and
[circuits-diagrams](https://github.com/tonyday567/circuits-diagrams) for string
diagrams and SVG rendering.

## Contributing and license

[Bug reports and pull requests](https://github.com/tonyday567/circuits/issues)
are welcome. See [CONTRIBUTING.md](CONTRIBUTING.md) for setup, canonical
examples and oracles, formatting, and the verification gates. Participation is
covered by [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md); report security issues
privately as described in [SECURITY.md](SECURITY.md).

`circuits` is released under the BSD 3-Clause License; see [LICENSE](LICENSE).
Copyright Tony Day (c) 2025–2026.

## Thanks

The traced-monoidal axioms took their initial shape from
[Launchbury, Krstic & Sauerwein (2013)](https://doi.org/10.4204/eptcs.129.9).
LLMs and agents helped with category theory, coding, refactoring, and
documentation.

[![Hackage](https://img.shields.io/hackage/v/circuits.svg)](https://hackage.haskell.org/package/circuits)
[![build](https://github.com/tonyday567/circuits/actions/workflows/haskell-ci.yml/badge.svg)](https://github.com/tonyday567/circuits/actions/workflows/haskell-ci.yml)
