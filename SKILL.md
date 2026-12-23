---
name: circuits
description: Agent cold start for circuits: open two-lane channel, separated/fused forms, Moore/Poles/Lens, runners, trace and Knot, structural maps, representations, and verification.
---

# circuits — agent cold start

Import the owning modules explicitly. They bring the library's own `id` and
`(.)`, so hide the Prelude versions:

```haskell
import Prelude hiding (id, (.))
import Circuit.Category (id, (.), (.>))
import Circuit.Channel (Channel (..), Moore, Step (..), fold, scan)
import Circuit.Hyper (encode, observe)
import Circuit.Syntax (Layer (..), Syntax (Lift))
import Circuit.Tensor (SemiTensor (tensor), Symmetric (braid), innerSwap)
import Circuit.Knot (FreeTrace, Knot (..))
import Circuit.Trace (assoc', outerSwap, trace)
```

A **channel** is the open two-lane body `arr (t ch i) (t' ch' o)`: one lane is
the pre/post channel `ch`/`ch'`, the other the input/output interface `i`/`o`.
The body is open — seeding, observation, elimination, feedback, and tape iteration
belong to packagings and runners. The names preserve different capabilities:

- `Channel` is the separated form with independent `commit` and `emit` legs.
- `Step` is the fused form `arr (t ch i) (t' ch' o)`; at `(,)` it is a Mealy
  alias. `Step` and `Channel` are `Functor` in the observation `o` — `fmap`
  moves the output only — with `Foldable`/`Traversable` where the arrow's
  result and emitted tensor are containers; `tape` is the separate input-side
  traversal.
- `Moore` is the recurrent separated alias `Channel t (,) ch ch ch () arr i o`;
  `Poles` is the memoryless `(Const, Const)` `Channel` alias.
- `Body` is the diagonal open-transition alias; `Lens` is the off-diagonal
  alias and hosts `lens`/`uniformLens`/`applyLens`/`composeLens`.
  `uniformLens` means the update ignores the source channel, distinct from
  the `Uniform` interface.
- `Knot` hides the feedback channel existentially; `Net`/`FreeTrace` keep
  static wiring inspectable; `Hyper` is final.

Fused and separated share the two-lane body and structural wiring; separated
additionally exposes legs. Hiding changes capabilities: a runner cannot seed
or observe a hidden channel. Hiding a diagonal `Step` is `Knot` of its arrow:
total and lossless at the body level, with no general inverse. `scan`/`fold` and `trace` are different
semantics of the same body; neither is the universal runner.

**Entry ladder.** The [readme](readme.md#example-ladder) walks six checked
steps from function/pair `Moore`/`trace` through `FreeTrace`/`Net`,
dagger/bimonoid rows, shared-medium scheduling, and `Hyper`; its
[glossary/name map](readme.md#glossary-and-name-map),
[type-application notes](readme.md#type-applications-and-constrained-entry-points),
[`bind unit` caveat](readme.md#layer-folds-and-the-bind-unit-caveat), and
[peripheral positioning](readme.md#peripheral-vocabulary-and-client-ecosystems)
are the canonical narrative. This card links to them rather than duplicating
the ladder.

The tensors and base arrow are independent parameters: `(,)`, `Either`, and
`These` give different channel behaviour; `(->)` and `K m` are the standard
arrows.

## Channels before runners

`Channel` keeps two legs independent:

```haskell
commit :: arr (t prei i) posti
emit   :: arr preo (t' posto o)
```

It does not impose an order between them. The important packagings are:

- `Body` identifies the channel produced by `commit` with the channel consumed
  and returned by `emit`; `fuse` composes the legs, so output observes the
  fresh channel. Fusion is a retraction onto steps: `padIn` tensors a step's
  input lane into the body's channel, `padOut` its output lane, so `fuse` is
  surjective and not injective — what a step may lack is a channel-preserving
  factorisation, not a body.
- `Lens` is the off-diagonal channel alias: `update :: (ch, i) -> ch'` and
  echo `emit :: ch -> (ch, o)` (`view = snd . emit`); the fanout that reads the
  old channel is an axioma witness, `idLens`/`composeLens` form a category on
  pairs, and `asVanLaarhoven` bridges to a standard van Laarhoven lens.
- `Moore` is the recurrent separated alias: emit echoes the channel beside the
  observation, so `Moore (,) ch = Lens ch ch` and `seal` projects back to the
  unit; a fused `Step` at `(,)` is a Mealy machine; `Poles` is the memoryless
  corner.
- Bodies join through their shared `emit .> commit` boundary (`glue`). That is
  assembly, not `Category` composition, and `fuse (glue b1 b2) = fuse b1 .>
  fuse b2` is the square the axioma app checks.

`scan` and `fold` run a Moore machine over any `Foldable`. `scan` observes the
supplied channel first and then every post-commit channel, including a singleton
observation for empty input; `drop 1 . scan` drops that first observation.
`fold` observes only the final channel, or the supplied channel for empty
input, and requires finite input.

```haskell
let counter = Channel (\(n, i) -> n + i) (\n -> (n, n)) :: Moore (,) Int (->) Int Int
scan 0 counter [1,1,1]
-- [0,1,2,3]
fold 0 counter [1,1,1]
-- 3
scan 0 counter []
-- [0]
drop 1 (scan 0 counter [1,1,1])
-- [1,2,3]
```

## Feedback is not tape running

`trace` eliminates a channel: `arr (t a b) (t a c) -> arr b c`.

- At `(,)`, it ties a lazy knot. The body must produce the fresh channel's
  constructor before demanding the recursive value.
- At `Either`, `Left` continues and `Right` exits.
- At `These`, `This` continues; `That` and `These` exit. `These` carries a
  final residual as well as the payload, while the current elimination returns
  only the payload.

The same recent-window function shows why a seeded tape and a knot are not
interchangeable:

```haskell
let win (ns, i) = (i : ns, take 3 (i : ns))
let window = Channel (\(ns, i) -> i : ns) (\ns -> (ns, take 3 ns)) :: Moore (,) [Int] (->) Int [Int]
scan [] window [1,2,3,4]
-- [[],[1],[2,1],[3,2,1],[4,3,2]]
trace win 7
-- [7,7,7]
```

There is no tape in the knot. The recursive window is constant; the tape runner
instead supplies `[]` and each later channel explicitly.

`Knot` is the one-knot normal form: `Arr` holds a plain base arrow, while `Knot`
holds one body with an existential channel. Composition fuses two knots into
one. `run` eliminates through `trace`; it supplies neither a seed nor a tape.
`Knot f` hides a diagonal `Step` channel without altering
the arrow, so `run (Knot f)` agrees with `trace f` on productive
feedback. It is total and lossless at the body level; there is no general
inverse. Unproductive feedback (the output demands the recursive channel before
a constructor appears) cannot be observed at `(,)`.

```haskell
run (Knot (\ ~(ns, ()) -> (0 : ns, take 3 ns)) :: Knot (,) (->) () [Int]) ()
-- [0,0,0]
```

## Small structural functions

`tensor` maps two arrows over separate wires. `braid` swaps two positions.
`outerSwap` swaps the outer positions of `t a (t b c)`, leaving the inner
payload in place. The derived `innerSwap = braid .> outerSwap .> assoc'` swaps
the two inner positions instead.

```haskell
tensor ((+1) :: Int -> Int) ((*2) :: Int -> Int) (3, 4)
-- (4,8)
braid (3, 4) :: (Int, Int)
-- (4,3)
outerSwap (1, (2, 3)) :: (Int, (Int, Int))
-- (2,(1,3))
innerSwap ((1, 2), 3 :: Int) :: ((Int, Int), Int)
-- ((1,3),2)
```

## Representations and folds

- `FreeTrace` is inspectable `Lift` / composition / `SigTrace` syntax. It keeps
  the tree, rather than normalising it to one loop.
- `Knot` forgets the tree and hides the channel, retaining only `Arr` or one
  fused feedback knot.
- `Net` is feedback-free symmetric-monoidal wiring with bimonoid rows. Its
  structural class instances (`Tensor`, `Symmetric`, `Copy`, `Merge`, ...)
  and row constructors (`copyNet`, `mergeNet`, `parNet`, ...) make it usable
  free syntax. `asFreeTrace` maps it to `FreeTrace`, turning structural rows into
  opaque `Lift` arrows; for a concrete `Net w arr` term `n`,
  `run n == eval (asFreeTrace n)`.
- `Hyper` is the final continuation encoding. `encode` maps function-based
  `FreeTrace` into it, `observe` extracts a function, and
  `observe . encode = eval`. `runHyper` eliminates a `Hyper a a`; it is not the
  generic `run` fold.

For `Syntax`, `eval` folds to the base arrow and `evalInto` to a chosen target.
For any `Layer` (`Free`, `Knot`, `Net`, `SMC`, `FreeTrace`), `unit` includes a
generator, `run` folds within the base category, and `bind` folds through an
arrow mapping to a lawful target. The generic laws are `bind h . unit = h`
and `bind unit = id`; the latter holds only up to structural unfolding for
layers with structural rows, where folding turns syntax rows into target
operations or `Lift`s. It agrees by value (see the readme's worked `Net`
example).
`Circuit.Axioma.Test` is the library's small public oracle kit (`Axiom`
name/claim/check, `axiom`/`assert`/`assertIO`, `runAxiom`, `printCircle`);
the executables own topic dispatch, rendering and CLI parsing.

Supporting vocabulary, not core circuit structure: `Circuit.Uncons`
(token-stream `Uncons`/`Cons`/`Snoc`/`Stream` interfaces with `These`
boundaries; independent of channel runners). The post/name provenance graph
lives in the `bus` package (`Bus.Post`, `Bus.Log`). The interface vocabulary
`Uniform`,
`Pos`/`Dir` and `Dirichlet` lives in `Circuit.Category` beside the category
and comonad names. The `State`/`Store`/
internal-hom currying and `Pro` presentations in `Circuit.Channel` are
secondary views of the two-lane body.

```haskell
observe (encode (Lift (+1) :: FreeTrace (,) (->) Int Int)) 41
-- 42
```

## Contributor checks

Use GHC2024 and pin ambiguous tensor/base-arrow choices explicitly, for example
`:: FreeTrace (,) (->) Int Int`, `copyNet :: Net (,) (->) Int (Int, Int)`, or
`discard @(,) (5 :: Int)`/`zero @(,) () :: Int` (the tensor cannot be inferred
from `Unit t`). Build before running docspec so it sees the current library. `cabal-docspec`, `ormolu`, `hlint`, and `cabal-gild` are
external tools (install with `cabal install cabal-docspec ormolu hlint
cabal-gild`); see [CONTRIBUTING.md](CONTRIBUTING.md) for setup.

```bash
cabal build all
cabal run circuits-axioma -- all
cabal-docspec                         # or --module Circuit.Channel
scripts/verify-examples.sh
ormolu --mode check $(git ls-files '*.hs')
hlint .
cabal-gild --mode check circuits.cabal
cabal check
```

The source Haddock carries the executable anchors and design notes. Longer,
paste-friendly walkthroughs live in
[circuits-examples](https://github.com/tonyday567/circuits-examples). Public
overview: [readme.md](readme.md); optional deeper companion:
[other/circuits-dev.md](other/circuits-dev.md); contribution details:
[CONTRIBUTING.md](CONTRIBUTING.md).
