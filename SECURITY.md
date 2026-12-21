# Security Policy

The project is pre-1.0. Security fixes target the unreleased development line
(`0.3.0.0` at present) and the latest published release where practical; older
published versions may not receive fixes.

## Reporting a vulnerability

Please do not open a public issue for security-sensitive reports.

Use GitHub's private vulnerability reporting / security advisories for this
repository:

<https://github.com/tonyday567/circuits/security/advisories/new>

or email the maintainer, Tony Day, at <tonyday567@gmail.com>. Include the
affected version or commit, a minimal reproduction, the impact, and any
suggested fix. We will acknowledge the report and coordinate disclosure; please
allow reasonable time for a fix before public disclosure.

`circuits` is a pure Haskell library: it does not make network requests or
launch child processes. `Circuit.Axioma.Test` is a small oracle kit
(`Axiom` checks, helpers, `runAxiom`, `printCircle`) for the optional
`circuits-axioma` executable; the executable owns its command-line parser and
topic dispatch.
Concerns about type or semantic safety, resource use, or a misleading example
are still welcome through the private route if you believe they have security
impact.
