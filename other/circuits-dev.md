# circuits onboarding ⟜ channels, legs, and running

> Dated companion note (21 Dec 2026; retained from the early `0.3.0.0` channel-API documentation pass). The current public API uses explicit `Circuit.*` module imports; the old `Circuit` re-export module has been removed in `0.3.0.0`. Current canonical entries are [readme.md](../readme.md) and [SKILL.md](../SKILL.md): the readme carries the six-step entry ladder, glossary/name map, type-application notes, `bind unit` caveat, and peripheral-module positioning; SKILL.md is the agent cold start. This note remains optional deeper practice/design context and does not duplicate that ladder.

step ⟜ begin with the open two-lane, two-ended body `arr (t ch i) (t' ch' o)`
  ⟜ the channel lane `ch`/`ch'` and interface lane `i`/`o` are one morphism, not two independent arrows; `Step` fuses that shape and carries neither seed nor runner
  ⟜ tensor and base arrow stay parameters: `(,)`, `Either`, `These` and `(->)`, `K m` change what the same body means; currying, State/Store and profunctor views are secondary readings, not the definition

channel ⟜ `Channel t t' prei posti preo posto arr i o` exposes separated `commit` and `emit` legs with independent positions
  ⟜ output instances act on `o` only: `Functor` wherever `arr preo` and `t' posto` are functors, `Foldable`/`Traversable` only when they are containers; `fmap` leaves commit and the emitted channel alone, and `tape` (input traversal) is a different traversal from output `traverse`
  ⟜ commit maps a pre-channel and input to a post-channel; emit maps a pre-output channel to a post-output channel and output; no order is imposed between them
  ⟜ seeding, observation, elimination, feedback and tape iteration belong to packagings and runners rather than the body
  ⟜ `Body t t' ch ch' arr i o` is the diagonal fresh-channel corner `Channel t t' ch ch' ch' ch' arr i o`; `fuse` composes commit then emit so output observes the fresh channel. Fusion is a retraction onto steps: `padIn` pads every step's input lane into the body's channel (`t ch i`), `padOut` its output lane, so `fuse` is surjective but not injective, and what a step may lack is a channel-preserving factorisation rather than a body. The other corners (a lens by fanout, an optic through a residual, a pro at `Const`) route the same fused `Step` differently and live as axioma witnesses, not exports
  ⟜ bodies assemble through the shared emit/commit boundary (`glue`); it is assembly, not `Category` composition, and the square `fuse (glue b1 b2) = fuse b1 .> fuse b2` is theory checked in the axioma app

names ⟜ use the representation names precisely
  ⟜ there is no missing `Circuit` sum type to add; these representations preserve different capabilities
  ⟜ `Moore t ch arr i o` is the recurrent separated corner `Channel t (,) ch ch ch () arr i o`: commit consumes old channel plus input, emit observes the channel alone; a fused `Step` at `(,)` is a Mealy machine; `Poles ch arr i o` is the memoryless `(Const, Const)` channel with one write and one read leg and no previous channel entering either
  ⟜ `Lens ch ch' arr i o` is the off-diagonal channel with update and old-channel view; `Optic` and `Pro` are residual and serial factorisations, not extra machine records
  ⟜ `Uniform i o` (in `Circuit.Category`) is the interface vocabulary: positions `o`, directions `i`, and `Dirichlet` pairing (`Dirichlet (Uniform i o) (Uniform j p) = Uniform (i, j) (o, p)`); `uniformLens` is named for its update ignoring the source channel, distinct from a `Uniform` interface where one direction set sits at every position

runner ⟜ a machine does not determine how it is run
  ⟜ scheduling, composition, output delivery and backpressure are semantic choices, not incidental plumbing
  ⟜ `scan` and `fold` run a `Moore (,)` over any `Foldable`; they are the whole runner surface — the old `scanM`/`foldM` list aliases and the `scanM_` post-only runner are gone, and `drop 1 . scan` is the post-only reading. The seed belongs to the runner or upstream channel, never to the bare machine
  ⟜ `scan` observes the supplied channel first and then every post-commit channel; empty input gives the singleton initial observation. `drop 1 . scan` drops that initial observation and gives none for empty input. `fold` observes only the final channel and gives the supplied channel for empty input; it forces each commit and requires finite input
  ⟜ `Knot` in `Circuit.Knot` hides the feedback channel existentially as `Arr` or one `Knot`; `run` (through the `Layer` instance) eliminates it with `trace`. Hiding a diagonal `Step` is `Knot` of its arrow: it hides the channel without altering the underlying arrow, is total and lossless at the body level, has no general inverse, and `run (Knot f)` agrees with `trace f` on productive feedback
  ⟜ the same body can have different runs: the recent-window `Moore` body under `scan [] window [1,2,3,4]` gives `[[],[1],[2,1],[3,2,1],[4,3,2]]` over an explicit tape, while `trace win 7` eliminates the hidden channel as a constant stream and gives `[7,7,7]`; a knot supplies no tape or seed, and productivity at `(,)` is required

lens ⟜ function-corner lens helpers live in `Circuit.Channel` in `ch ch' i o` order
  ⟜ `lens view update`, `uniformLens view update`, `applyLens`, and `composeLens` build and run the pair-level update/view legs; `applyLens l s` returns the old-channel view and the update section, and `composeLens g f` runs `f` then `g` with views forward and updates threaded back
  ⟜ reading a lens as `Store`/`State` or a `Channel` as an internal hom is a presentation choice; neither turns the channel into a profunctor definition or adds an obligatory universal runner

static ⟜ running names the semantics of one run; the static representation is its dual
  ⟜ `Net` keeps symmetric-monoidal and bimonoid wiring inspectable without feedback; `FreeTrace` keeps `Lift`, sequential composition and trace syntax as a tree; `asFreeTrace` sends `Net` to `FreeTrace` by making structural rows opaque base arrows; for a concrete `Net w arr` term `n`, `run n == eval (asFreeTrace n)`
  ⟜ `Knot` forgets the syntax tree and hides the channel, while `Hyper` is the final continuation encoding: `encode` maps function-based `FreeTrace` into it, `observe` extracts a function, and `observe . encode = eval`; `runHyper` eliminates a `Hyper a a` rather than acting as the generic `Layer` fold
  ⟜ equal attention to wiring and running is the point: composition, tensor, braid and feedback moves share construction, but hiding the channel changes which external operations remain available
  ⟜ hiding is a capability change, not just a type wrapper: an external runner can no longer seed or observe the channel directly

practice ⟜ practice notes at the schedule level
  ⟜ an agent has channel shape in most senses: backend invocation, token emission, tools, cancellation and publication need not collapse into one opaque turn; a REPL transition can fit `Step` while its blocking and buffering choices remain runner choices
  ⟜ the 0.2 `Ends`/`Out`/`In`, box, queue, `openSTM`, and `openIO` APIs were removed in `0.3.0.0` and have no same-named core replacement. A queue can still be described as a machine on a wire with push and pop as legs, but the current library supplies no queue or STM runner; an empty pop is a runner choice, not a library operation
  ⟜ offered descriptions with forced turns in both directions and missing turns elsewhere remain evidence that running and wiring must be understood together; unwiring means naming every machine composed and how each is currently run, distinguishing queue, REPL, agent and the code that wires them
  ⟜ `free-agent` and predecessors predate this clearer account; their behaviour and failures remain evidence, while runner-first architecture is not automatic authority

ground ⟜ early channel/design pass (20 Dec 2026), retained as an optional dated companion; canonical public entry path: `readme.md` (ladder, glossary, type applications, bind unit, peripheral modules), `SKILL.md` (agent cold start), and the owning module Haddocks; longer walkthroughs and companion examples live in the companion repositories linked from the readme.
