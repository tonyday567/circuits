---
name: circuits
description: Agent cold start for circuits: Channel/Body/Moore/Step, seeded runners, trace and Knot, structural maps, representations, and verification.
---

# circuits — agent cold start

Start with the umbrella import. It brings the library's own `id` and `(.)`, so
hide the Prelude versions:

```haskell
import Prelude hiding (id, (.))
import Circuit
```

The shared transition shape is
`Step t t' ch ch' arr i o = Step (arr (t ch i) (t' ch' o))`. The tensors and
base arrow are independent parameters: `(,)`, `Either`, and `These` give
different channel behaviour; `(->)` and `K m` are the standard arrows. A `Step`
is one fused, runnerless tick. `Mealy` is its machine-reading alias.

## Channels before runners

`Channel` keeps two legs independent:

```haskell
commit :: arr (t prei i) posti
emit   :: arr preo (t' posto o)
```

It does not impose an order between them. The important packagings are:

- `Body` identifies the channel produced by `commit` with the channel consumed
  and returned by `emit`; `bodyAsStep` composes the legs, so output observes the
  fresh channel.
- `Moore t ch arr i o` is the recurrent, bare-output corner. Its seed belongs
  to a runner or an upstream channel, not to the machine.
- `glue` joins two bodies through their shared `emit .> commit` boundary. It is
  assembly, not `Category` composition; `bodyAsStep` is the fusion back to one
  `Step`.

`scan` and `fold` run a Moore machine over any `Foldable`; `scanM` and `foldM`
are the list specialisations. `scan` observes the supplied channel first and
then every post-commit channel, including a singleton observation for empty
input. `fold` observes only the final channel, or the supplied channel for
empty input, and requires finite input.

```haskell
let counter = Channel (\(n, i) -> n + i) (\n -> ((), n)) :: Moore (,) Int (->) Int Int
scanM 0 counter [1,1,1]
-- [0,1,2,3]
foldM 0 counter [1,1,1]
-- 3
scanM 0 counter []
-- [0]
```

## Feedback is not tape running

`trace` closes a channel: `arr (t a b) (t a c) -> arr b c`.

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
let window = Channel (\(ns, i) -> i : ns) (\ns -> ((), take 3 ns)) :: Moore (,) [Int] (->) Int [Int]
scanM [] window [1,2,3,4]
-- [[],[1],[2,1],[3,2,1],[4,3,2]]
trace win 7
-- [7,7,7]
```

There is no tape in the knot. The recursive window is constant; the tape runner
instead supplies `[]` and each later channel explicitly.

`Knot` is the one-knot normal form: `Arr` holds a plain base arrow, while `Knot`
holds one body with an existential channel. Composition fuses two knots into
one. `run` eliminates through `trace`; it supplies neither a seed nor a tape.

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
- `Net` is feedback-free symmetric-monoidal wiring with bimonoid rows. `melt`
  maps it to `FreeTrace`, turning structural rows into opaque `Lift` arrows;
  `run @Net = eval . melt`.
- `Hyper` is the final continuation encoding. `encode` maps function-based
  `FreeTrace` into it, `observe` extracts a function, and
  `observe . encode = eval`. `runHyper` closes a `Hyper a a`; it is not the
  generic `run` fold.

For `Syntax`, `eval` folds to the base arrow and `evalInto` to a chosen target.
For any `Layer`, `unit` includes a generator, `run` folds within the base
category, and `bind` folds through an arrow mapping to a lawful target.

```haskell
observe (encode (Lift (+1) :: FreeTrace (,) (->) Int Int)) 41
-- 42
```

## Contributor checks

Use GHC2024 and pin ambiguous tensor/base-arrow choices explicitly, for example
`:: FreeTrace (,) (->) Int Int`. Build before running docspec so it sees the
current library.

```bash
cabal build all
cabal run circuits-axioma -- all
cabal-docspec                         # or --module Circuit.Channel
ormolu --mode check $(git ls-files '*.hs')
hlint .
cabal check
```

The source Haddock carries the executable anchors and design notes. Longer,
paste-friendly walkthroughs live in
[circuits-examples](https://github.com/tonyday567/circuits-examples).
