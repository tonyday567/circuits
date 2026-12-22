# Contributing

`circuits` is a small Haskell library for open two-lane channels, free traced
syntax, and explicit runners. Contributions are welcome through GitHub issues
and pull requests. For a quick orientation read [readme.md](readme.md) and
[SKILL.md](SKILL.md); module Haddocks own contracts and executable examples.
[other/circuits-dev.md](other/circuits-dev.md) is optional deeper context.

## Setup

Use GHC 9.10, 9.12, or 9.14 (matching `tested-with`) and cabal. From the
repository root:

```bash
cabal update
cabal build all
```

The contributor and verification tools are external to this package and are
ordinary cabal-installable tools (not needed to build the library):

```bash
cabal install cabal-docspec ormolu hlint cabal-gild
```

Regenerate the diagrams with Mermaid CLI (`mmdc`, from
`@mermaid-js/mermaid-cli`) from the editable sources in `docs/diagrams/`:

```bash
for f in docs/diagrams/*.mmd; do
  mmdc -i "$f" -o "${f%.mmd}.svg" -b white
done
```

## Scoped changes

- Keep changes small and semantically coherent, and preserve existing public
  API/types/module names unless a deliberate release-level change is agreed
  first (the version follows the PVP; `0.3.0.0` is the current unreleased
  version).
- Put executable teaching examples in the owning module Haddock; keep the
  canonical anchors in `Circuit.Channel`, `Circuit.Trace`, `Circuit.Knot`, `Circuit.Net`,
  and `Circuit.Hyper` rather than duplicating a tutorial.
- Update `readme.md` or `SKILL.md` when the public account changes, and add a
  `ChangeLog.md` entry for user-visible changes.
- Keep `Circuit.Axioma.Test` (the small oracle kit) and the Axioma topics as
  the executable oracle surface: add or adjust checks beside the behaviour they
  constrain, and avoid tautological or non-discriminating witnesses. Executables
  own their CLI dispatch and rendering; finite-enumeration helpers live with the
  clients that use them.
- No generated artifacts or private absolute paths in committed docs.

## Canonical examples and oracles

The readme and `SKILL.md` snippets are compiled and checked by a committed
harness:

```bash
scripts/verify-examples.sh
```

`cabal-docspec` checks the source Haddock `>>>` examples (after
`cabal build all`, which the docs runner needs). Run the oracle suite with:

```bash
cabal run circuits-axioma -- all
```

Individual topics are available, for example
`cabal run circuits-axioma -- machine` or `-- channel`.

## Formatting and review

Run these before sending a change:

```bash
cabal build all
cabal run circuits-axioma -- all
cabal-docspec
scripts/verify-examples.sh
ormolu --mode check $(git ls-files '*.hs')
hlint .
cabal-gild --mode check circuits.cabal
cabal check
```

For release checks also run `cabal haddock` and inspect `cabal sdist`. Format
Haskell with `ormolu --mode inplace <files>`; format the cabal file with
`cabal-gild --mode inplace circuits.cabal`. The GitHub workflow uses the same
build/oracle/cabal-gild/ormolu/hlint/docspec checks (with a CI project file).

## Where to ask

- Open a GitHub issue at <https://github.com/tonyday567/circuits/issues> for
  bugs, documentation gaps, or design questions; a small failing example and
  the GHC/cabal version help.
- For conduct concerns or security-sensitive reports, follow
  [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) and [SECURITY.md](SECURITY.md), or
  email the maintainer, Tony Day, at <tonyday567@gmail.com>.
