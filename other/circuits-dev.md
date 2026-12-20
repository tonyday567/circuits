# circuits onboarding ⟜ channels, legs, and running

> Dated companion note (21 Dec 2026; checked against circuits baseline `93c995c`, with `stepAsKnot` landed at `3af73ee`). The current public API uses explicit `Circuit.*` module imports; the old `Circuit` re-export module has been removed in `0.3.0.0`. Current canonical entries are [readme.md](../readme.md) and [SKILL.md](../SKILL.md); this note remains optional deeper context. Historical companion cards mentioned below are archived under `~/storage/coffee-cards/`.

step ⟜ begin with the open two-lane, two-ended body `arr (t ch i) (t' ch' o)`
  ⟜ the channel lane `ch`/`ch'` and interface lane `i`/`o` are one morphism, not two independent arrows; `Step` fuses that shape and carries neither seed nor runner
  ⟜ tensor and base arrow stay parameters: `(,)`, `Either`, `These` and `(->)`, `K m` change what the same body means; currying, State/Store and profunctor views are secondary readings, not the definition

channel ⟜ `Channel t t' prei posti preo posto arr i o` exposes separated `commit` and `emit` legs with independent positions
  ⟜ commit maps a pre-channel and input to a post-channel; emit maps a pre-output channel to a post-output channel and output; no order is imposed between them
  ⟜ seeding, observation, closure, feedback and tape iteration belong to packagings and runners rather than the body
  ⟜ `Body t t' old new arr i o` is the diagonal fresh-channel corner `Channel t t' old new new new arr i o`; `bodyAsStep` composes commit then emit so output observes the fresh channel, while `lensAsStep`, `opticAsStep`, and `proAsStep` fan out or route the same fused `Step` differently
  ⟜ `glue` assembles bodies through the shared emit/commit boundary; it is assembly, not `Category` composition, and `bodyAsStep (glue ...)` recovers the shared fused behaviour

names ⟜ use the representation names precisely
  ⟜ there is no missing `Circuit` sum type to add; these representations preserve different capabilities
  ⟜ `Moore t ch arr i o` is the recurrent separated corner `Channel t (,) ch ch ch () arr i o`: commit consumes old channel plus input, emit observes the channel alone; `Mealy` is the fused `Step` alias; `Poles ch arr i o` is the memoryless `(Const, Const)` channel with one write and one read leg and no previous channel entering either
  ⟜ `Lens ch ch' arr i o` is the off-diagonal channel with update and old-channel view; `Optic` and `Pro` are residual and serial factorisations, not extra machine records
  ⟜ `Uniform i o` (in `Circuit.Uniform`) is the interface vocabulary: positions `o`, directions `i`, Dirichlet pairing, and `Eval`/`At` as a chosen position with a direction assignment; `Dirichlet` is definitionally the pair; `uniformLens` is named for its update ignoring the source channel, distinct from a `Uniform` interface where one direction set sits at every position

runner ⟜ a machine does not determine how it is run
  ⟜ scheduling, composition, output delivery and backpressure are semantic choices, not incidental plumbing
  ⟜ `scan` and `fold` run a `Moore (,)` over any `Foldable`; `scanM`, `scanM_`, and `foldM` are list specialisations. The seed belongs to the runner or upstream channel, never to the bare machine
  ⟜ `scan` observes the supplied channel first and then every post-commit channel; empty input gives the singleton initial observation. `scanM_` drops that initial observation and gives none for empty input. `fold` observes only the final channel and gives the supplied channel for empty input; it forces each commit and requires finite input
  ⟜ `Knot` in `Circuit.Trace` hides the feedback channel existentially as `Arr` or one `Knot`; `run` (through the `Layer` instance) eliminates it with `trace`. `stepAsKnot :: Step t t s s arr a b -> Knot t arr a b` (`Step f` to `Knot f`) is the named Step/Knot seam in `Circuit.Channel`; it hides the channel without altering the underlying arrow, is total and lossless at the body level, has no general inverse, and `run (stepAsKnot (Step f))` agrees with `trace f` on productive feedback
  ⟜ the same body can have different runs: the recent-window `Moore` body under `scanM [] window [1,2,3,4]` gives `[[],[1],[2,1],[3,2,1],[4,3,2]]` over an explicit tape, while `trace win 7` closes the hidden channel as a constant stream and gives `[7,7,7]`; a knot supplies no tape or seed, and productivity at `(,)` is required

lens ⟜ function-corner lens helpers live in `Circuit.Channel` in `ch ch' i o` order
  ⟜ `lens view update`, `uniformLens view update`, `applyLens`, and `composeLens` build and run the pair-level update/view legs; `applyLens l s` returns the old-channel view and the update section, and `composeLens g f` runs `f` then `g` with views forward and updates threaded back
  ⟜ reading a lens as `Store`/`State` or a `Channel` as an internal hom is a presentation choice; neither turns the channel into a profunctor definition or adds an obligatory universal runner

static ⟜ running names the semantics of one run; the static representation is its dual
  ⟜ `Net` keeps symmetric-monoidal and bimonoid wiring inspectable without feedback; `FreeTrace` keeps `Lift`, sequential composition and trace syntax as a tree; `melt` sends `Net` to `FreeTrace` by making structural rows opaque base arrows, with `run @Net = eval . melt`
  ⟜ `Knot` forgets the syntax tree and hides the channel, while `Hyper` is the final continuation encoding: `encode` maps function-based `FreeTrace` into it, `observe` extracts a function, and `observe . encode = eval`; `runHyper` closes a `Hyper a a` rather than acting as the generic `Layer` fold
  ⟜ equal attention to wiring and running is the point: composition, tensor, braid and feedback moves share construction, but hiding the channel changes which external operations remain available
  ⟜ hiding is a capability change, not just a type wrapper: an external runner can no longer seed or observe the channel directly

practice ⟜ the agent, queue and REPL lessons still hold at the schedule level
  ⟜ an agent has channel shape in most senses: backend invocation, token emission, tools, cancellation and publication need not collapse into one opaque turn; a REPL transition can fit `Step` while its blocking and buffering choices remain runner choices
  ⟜ a queue is a machine on a wire with push and pop as legs; an empty pop is either waiting in STM or a failure according to the runner; composition such as `fq .> m .> bq` attaches front and back queues to a step-style machine and makes agreement and confusion pinpointable
  ⟜ offered descriptions with forced turns in both directions and missing turns elsewhere remain evidence that running and wiring must be understood together; unwiring means naming every machine composed and how each is currently run, distinguishing queue, REPL, agent and the code that wires them
  ⟜ `free-agent` and predecessors predate this clearer account; their behaviour and failures remain evidence, while runner-first architecture is not automatic authority

ground ⟜ source checked at circuits baseline `93c995c`; `stepAsKnot` verified and landed at `3af73ee`: `Circuit.Channel`, `Circuit.Trace`, `Circuit.Category`, `Circuit.Uniform`, `readme.md`, `SKILL.md`; optional historical context without prerequisites: archived coffee cards `uniform` and `universal-pairing` under `~/storage/coffee-cards/`
