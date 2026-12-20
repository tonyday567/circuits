# mono decision — coder1 (race pair A)

intent ⟜ record the keep/park decision for `Circuit.Poly`'s reduction to the
Mono core, the public vocabulary, the PTensor and universal-pairing answers,
the consumer migration plan, and the gate evidence. Card `loom/mono.md` is
owned by deep; this file lives in the candidate worktree.

naming note (20 Dec 2026) ⟜ historical record of the Mono reduction. The vocabulary has since been renamed: `Circuit.Poly` → `Circuit.Uniform` (`Uniform`, `Pos`, `Dir`, `Dirichlet`, `Eval`/`At`), `Mono`/`MonoI`/`PTensor`/`tensorMono`/`MooreP`/`EM` retired, and the function-corner lens helpers moved to `Circuit.Channel`; see `loom/uniform.md`.

position ⟜ decision made and implemented in `~/haskell/circuits-coder1`
(branch `race/coder1`, base `ecae079`). This is the round-2 stitched result
plus the race-mono-port items folded from coder2 @ `57022e9`: the coder1
core; coder2's additions (view-after-put and last-replacement-wins laws
over the non-identity first-component lens, explicit PTensor Pos/Dir
equality test, combined diagrams migration/docspec witness, committed cabal
scaffolding); and the stale ChangeLog advice to use `runMorphism` removed.
The losing branch `race/coder2` @ `57022e9` is cited as residual, not
deleted; its `ET`/`tensorEval` tensor value constructor and identity
`monoIn`/`monoDir` handles are not merged because the stitched target keeps
`Eval` as `EM` only, `PTensor` as the equated type family, and
`monoIn`/`monoDir` deleted. Keep the monomial/Dirichlet core; park the
general polynomial grammar, choice objects, composition object, netlist,
prism, and the `Morphism` GADT. Public vocabulary is plain
positions/directions pairs: the `Either Void` and `((),)` encodings are
gone. A Hom/curry/Mealy extension is not needed in Poly.

## keep

⟜ `Mono i o` — the one polynomial object, `o y^i`: directions `i`, positions
  `o`. The promoted constructor is `MonoI`; `Mono` is exported as a type
  synonym so consumers keep importing `Mono` by name.
⟜ `Pos`, `Dir` directly: `Dir (Mono i o) = i`, `Pos (Mono i o) = o`. No
  `Either Void`, no `((),)` unit in signatures, no `monoIn`/`monoDir`.
⟜ `PTensor` as a derived type family:
  `PTensor (Mono i o) (Mono j p) = Mono (i, j) (o, p)`. `tensorMono = id`
  witnesses that the two sides are the same type, not two connected types.
  `parallelProductReading` is the explicit Pos/Dir equality test:
  `Dir (PTensor (Mono i o) (Mono j p))` and
  `Pos (PTensor (Mono i o) (Mono j p))` are exactly the Mono pair's
  coordinates.
⟜ monomial `Eval`: `EM :: o -> (i -> x) -> Eval (Mono i o) x`, with `Functor`.
⟜ `MooreP` and the round trips `moorePAsEval`/`evalAsMooreP`;
  `cellAsEval`/`evalAsCell`.
⟜ `Lens s t a b` as the pair `(get :: s -> a, put :: s -> b -> t)` (a
  newtype), with `lens`, `uniformLens`, `applyLens`, and `composeLens`
  (`composeLens g f` is `g . f`; a four-parameter lens cannot be a
  `Category` instance of kind `k -> k -> Type`, so composition is a named
  function).
⟜ laws and round trips in `app/Axioma/Poly.hs` (15 axioms) plus doctests in
  `src/Circuit/Poly.hs`: composition identity/associativity, get-put,
  view-after-put, last-replacement-wins, uniform lens, Moore and cell round
  trips, tensor mono/equality witnesses, and the monomial universal pairing.
  View-after-put and last-replacement-wins are expressed once, over the
  non-identity first-component lens `Lens (Int, Int) (Int, Int) Int Int`;
  there are no duplicate identity-lens law tests.

## park / delete

⟜ Poly grammar objects `Y`, `Konst`, `Exp`, `Sum`, `Prod`, `Comp`.
⟜ `Eval` constructors `EY`, `EK`, `EE`, `ES`, `EP`, `ET`, `EC`.
⟜ `Netlist`, `toNet`/`fromNet`, `netRoundTrip`, `tensorUnitorL/R` (and
  primes), `tensorEval`, `nestedToComp`/`compToNested`, `compT`.
⟜ flat `Dir` approximations for `Sum` and `Comp`.
⟜ `Prism`, `prism`, `prismMatch`.
⟜ `Morphism` GADT (all constructors, including `ParT`/`CompT`, `Depend`,
  `Constant`, `Point`, `Tensor*`, `Comp*`) and `runMorphism`.
⟜ `monoIn`/`monoDir` — vacuous when `Dir (Mono i o) = i`.

reason ⟜ nothing in the fleet needed choice-as-object, composition-as-object,
netlists, prisms, general bundle morphisms, or morphism composition. The two
uses that touched `Morphism` are pair-level: a lens is `(get, put)`, and a
parameter-indexed lens family is a function `p -> Lens` (diagrams' `DiffP`
bridge). `Sum`/`Prod`/`Konst`/`Exp` survive only inside `circuits-sysl`,
which now owns its closed value grammar.

## PTensor answer

⟜ yes: `PTensor` is the parallel-product reading of directions derived from
  the Mono pair. `Mono i o ⊗ Mono j p ≅ Mono (i, j) (o, p)` is type equality
  after reduction (`tensorMono = id`), positions pair and directions pair.
  Two heads fire on one step, each with its own direction; there is no
  `Either` choice reading. The old `PTensor` object becomes a normalising
  spelling, and `Sum`/`Prod` choice objects drop out of the vocabulary.

## forcing test answer

⟜ no Hom/curry/apply/Mealy extension is needed in Poly.
⟜ a Moore on `Mono i o` at state `s` is `Lens s s o i` (`get = observe`,
  `put = commit`); its partner Mealy is `Lens (t, o) t i ()`; the closed step
  is `applyLens` on both (doctest `$universal-pairing` in `Circuit.Poly`).
⟜ the uncurried pairing `X ⊗ O y^I ⇒ Y` for monomial `X = Mono da a` is a
  function `(a, o) -> (da, i)`, i.e. `Lens (a, o) (da, i) () ()`; `toMealy`
  and `fromMealy` are inverse uncurrying (`pairingRoundTrip` axiom). With the
  `Either Void`/unit noise gone there is no bookkeeping left beyond
  uncurrying.
⟜ the old Poly could not express a general pairing inside `Morphism` without
  a bundle representation, Hom and curry/apply. The reduced core does not
  need one: the pairing and the theorem live over `Channel`/`Step` and pair
  lenses. The arbitrary-`X` statement, behaviour preservation and finite
  uniqueness stay with `loom/universal-pairing.md`; if a later client wants
  an internal hom inside Poly, add it with those behavioural oracles, not as
  a general `Morphism` GADT rebuild.

## migration plan — every consumer

`circuits-llm`
  ⟜ `src/Circuit/LLM/SSM.hs`: import `Dir, Mono, PTensor, Pos` (drop `Eval`,
    `monoIn`, `monoDir`, `Data.Void`); `mooreMorphism` and `ssmSystemVec`
    lose `Either Void` and the output unit; multi-head and coupled systems
    pattern-match `((h1, h2), (aff1, aff2))` directly and emit `(h1', h2')`.
  ⟜ `app/ssm-axioma.hs`: drop `monoIn`, call `f ((x, y), (a1, a2))` and
    destructure `(o1, o2)`.
  ⟜ scratch result: build PASS (47s), `circuits-llm-ssm-axioma` oracle PASS
    (25 checks, multi-head tensor/shared/coupled included).

`circuits-pca`
  ⟜ no source change: `Lens`, `lens`, `applyLens` names and semantics are
    unchanged. `Circuit.Poly.Lens` comments remain true.
  ⟜ scratch result: build PASS (2m14s), `circuits-pca-axioma` oracle PASS
    (`all ok`, 25 checks, including the `Circuit.Poly.lens` row face).

`circuits-prob`
  ⟜ `app/axioma.hs` only: import `Mono, MooreP`; drop `monoIn`; emit legs
    return `((), s)` instead of `((), (s, ()))`; commit inputs `((), (s, i))`;
    continuation probes lose the extra `((),)` layer; value-level doctests
    unchanged.
  ⟜ scratch result: build PASS (44s), `circuits-prob-axioma` oracle PASS
    (`All tests passed.`, 33 checks).

`circuits-rl`
  ⟜ `src/Circuit/RL/GridWorld.hs`: import `Dir, Mono, Pos`; drop
    `Data.Void`/`monoIn`/`monoDir`; `expectSystem :: ... i o` keeps the
    probe pattern `((), (s'', _))` because `Step` still pairs new state with
    output; `gridSystem :: ... Action State`;
    `mdpSystem :: ... Action (State, Double)`; `pomdpSystem` uses
    `Mono Action (State, Observation)` (formerly
    `Prod (Konst State) (Mono Action Observation)`), directions plain
    `Action`, positions `(State, Observation)`; probe patterns lose one
    tuple layer.
  ⟜ `app/axioma.hs`: POMDP shape label renamed to
    `Mono Action (State, Observation)`.
  ⟜ scratch result: build PASS, `circuits-rl-axioma` oracle PASS (all 28
    checks, including both MDP/POMDP shape checks).

`circuits-inference`
  ⟜ `src/Circuit/Inference/HMC.hs`: `observeLeg s = s` in `leapfrogSystem`
    and `yoshida4System` (drop the `(s, ())` position unit).
  ⟜ `src/Circuit/Inference/SMC.hs`: import `Dir, Mono, MooreP`; drop
    `Poly (..)` and `Data.Void`; `SMCPoly = Mono () (State, Double)` (the old
    `Prod (Prod (Konst State) (Exp ())) (Konst Double)`); `smcIn = id`;
    `commitLeg` drops the `absurd` branches and matches `(x, (s, ()))`;
    `emitLeg = embed (\s' -> ((), (s', obsProb o s')))`; the total-weight
    probe pattern still binds `w`.
  ⟜ `app/axioma.hs`: `commitLeg (seed, Right seed)` becomes
    `commitLeg (seed, seed)` in the leapfrog and Yoshida checks.
  ⟜ scratch result: build PASS, `circuits-inference-axioma` oracle PASS
    (16 checks: SMC polynomial shape, HMC/Yoshida
    agreement/reversibility/order; all checks passed).

`circuits-sysl`
  ⟜ `src/Circuit/SysL.hs`: SysL owns its closed value grammar
    `data SysLVal (t :: Ty) (v :: Type)` with `SOne/STimes/SZero/SLeft/SRight`;
    `PolyVal` converts `Val <-> SysLVal t`; `SysLTy` and `GradedPoly` are
    dropped (`Domain` is the closed type interpretation); `thenLens` and
    `applyThen` use `Lens`; imports reduce to `Lens, applyLens, lens`.
  ⟜ `README.md`: replace the `SysLTy` polynomial table and `Eval` view text
    with `Domain`/`SysLVal` wording.
  ⟜ scratch result: build PASS (36s), `circuits-sysl-axioma` oracle PASS
    (1s, `all green`: the ten oracles S1–S10).

`circuits-diagrams`
  ⟜ `src/Circuit/Poly/Int.hs`: `Lens a da b db` in `causal`, `composeLens`
    in the knot doctest, imports `Lens, applyLens, composeLens, lens`.
  ⟜ `src/Circuit/Poly/DiffP.hs`: `diffPAt :: DiffP p a b -> p -> Lens a a b b`;
    `diffPAsFamily = diffPAt` (the `Depend` copower is gone);
    `diffPFromFamily` takes `p -> Lens a a b b`.
  ⟜ `src/Circuit/Poly/StringDiagram.hs`: `Box_`, `box`, `boxLabelled` take
    `Lens a da b db`; `prismBox` already owns its `PrismBox_`.
  ⟜ `app/axioma.hs`: parked-Poly phases removed — cartesian structure,
    netlist round trips, composition-product iso and monoidal structure,
    `runMorphism` naturality, and the Poly `prism`/`prismMatch` block; the
    tensor phase is rewritten over `tensorMono` and a two-head Moore; lens
    category laws use `composeLens` with a polymorphic `idLens`; string
    diagram boxes take `Lens`; `cellFromEval` uses `EM`; the `DiffP` bridge
    and `prismBox` phases keep their meaning.
  ⟜ combined diagrams witness (no diagrams repository edited; the scratch
    copy under `~/.hermes/cache/scratch/mono-mig/diagrams` points at
    `/Users/tonyday567/haskell/circuits-coder1/circuits.cabal`, and the
    focused `app/mono-axioma.hs` plus its cabal stanza are copied from
    coder2's `scratch/mono-round2-coder2`; log
    `round3-diagrams-witness.txt`):
    - full migrated oracle: `cabal run exe:circuits-diagrams-axioma` →
      86 PASS, 0 FAIL, `All tests passed` (2.8s warm; cold build 4m57s in
      this scratch; coder2's log `diagrams-pass1.log`: 112.9s).
    - focused 8-check migration oracle: `cabal run
      exe:circuits-diagrams-mono-axioma` → 8 PASS (`causal pair lens`,
      `point-dependent causal lens`, `pair-lens composition`, `Int
      composition matches pair-lens composition`, `StringDiagram box
      executes pair lens`, `StringDiagram label survives`, `DiffP
      fixed-parameter lens`, `DiffP family round trip`), `all green`
      (10.6s including build; coder2's `diagrams-pass1.log` records 4.18s
      for the same eight).
    - linked docspec: after `cabal build lib:circuits-rel`,
      `cabal-docspec --module Circuit.Poly.Int` → Total 2503; Tried 1269;
      Skipped 1234; Success 1269; Errors 0; Failures 0;
      `peu.completed: OK` (31.5s; coder2's `diagrams-docspec-pass1.log`
      reports the same 1269/1269 in 31.9s).
    The `Circuit.Poly.Int` doctests are migrated to pair lenses and
    `composeLens`; the linked plan also carries the migrated
    StringDiagram/DiffP and candidate Poly doctests.

`trystero`
  ⟜ imports `Circuit.Poly.StringDiagram ()` only; no change.

`numhask`
  ⟜ `NumHask.Data.Poly` is an unrelated module; no change.

## gates and exact results

⟜ `fare gate --docspec` (port tree):
  `GATE PASS (9.5s): build 0.1s, ormolu 0.5s, hlint 5.7s, docspec 3.2s;
  docspec scope: repository=circuits (linked local projects excluded)`.
  `ormolu --mode check` on `src/Circuit/Poly.hs`, `app/Axioma/Poly.hs`,
  `app/circuits-axioma.hs`, and `src/Circuit.hs` also passes.
⟜ `cabal run circuits-axioma -- poly`: 15 PASS, `All tests passed.`
  (including view-after-put and last-replacement-wins on the non-identity
  first-component lens, and PTensor Pos/Dir equality).
⟜ downstream scratch projects live in
  `~/.hermes/cache/scratch/mono-mig/<pkg>/`, each with a `cabal.project`
  pointing at `/Users/tonyday567/haskell/circuits-coder1/circuits.cabal` and
  the absolute local dependency paths. Commands and results recorded in
  `~/.hermes/cache/scratch/mono-mig/consumer-results.txt`.
  ⟜ llm SSM: PASS (25 PASS, 0 FAIL).
  ⟜ pca: PASS (25 ok, 0 FAIL).
  ⟜ prob: PASS (33 PASS, 0 FAIL).
  ⟜ rl: PASS (28 PASS, 0 FAIL).
  ⟜ inference: PASS (16 PASS, 0 FAIL).
  ⟜ sysl: PASS (`all green`, ten oracles S1–S10).
  ⟜ diagrams: PASS (86 PASS, 0 FAIL).
  ⟜ round-2 rerun against the stitched candidate: all seven oracles exit 0
    with the same counts; log `round2-oracle-results.txt` alongside
    `consumer-results.txt` and `retry-results.txt`.

## residual

⟜ `circuits-prob-axioma-pipeline` was not run; it imports no `Circuit.Poly`
  surface.
⟜ `cabal.project` is committed scaffolding: the base commit tracked an empty
  file, and it now carries `packages: circuits.cabal` so unqualified cabal
  commands work in a clean worktree.
⟜ losing branch `race/coder2` @ `57022e9` remains as residual for placement
  (not deleted, not merged wholesale): its `ET`/`tensorEval` tensor value
  constructor, `monoToTensor`/`tensorToMono` value isos, and identity
  `monoIn`/`monoDir` handles are not in the stitched core; the stitched
  core keeps `Eval` as `EM` only, `PTensor` as the equated type family, and
  `monoIn`/`monoDir` deleted. The two extra law names are carried once on
  the non-identity first-component lens, as coder2 does; the ChangeLog no
  longer advises using the deleted `runMorphism`.
⟜ the parked surface is deleted from the module, not preserved in this
  branch; the old implementation remains at base `ecae079` and in
  `~/haskell/circuits`.
⟜ `loom/mono.md` is owned by deep and is not edited here; no review is
  claimed, and the card is not marked done pending runner/hermes-tui
  confirmation.
