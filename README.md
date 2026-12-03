# MPCClean

Lean 4 + Mathlib workspace for an attempt to formalize work on Montgomery's
pair correlation conjecture for the zeros of the Riemann zeta function.

- Lean: `v4.36.0` (see `lean-toolchain`)
- Mathlib: `v4.36.0` (pinned in `lakefile.toml`)

## Building

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get   # download Mathlib's prebuilt files (much faster than building Mathlib)
lake build
```

## Continuous integration

Every push and pull request runs `.github/workflows/lean_build.yml` on GitHub
Actions: it installs Lean, fetches the Mathlib cache, builds the project and
lists any `sorry`. A theorem counts as Lean-checked only when the build is green
**and** its `#print axioms` line in the build log shows no `sorryAx` (only
`propext`, `Classical.choice`, `Quot.sound`). Assumptions such as RH go in as
explicit hypotheses of a theorem, never as `axiom` declarations.

## Layout

- `MPCClean.lean`: root file; imports every file under `MPCClean/`.
- `MPCClean/Basic.lean`: setup check against Mathlib's `riemannZeta` and
  `riemannZetaZeros`.

New files go in `MPCClean/` and must be added as an import to `MPCClean.lean`
so that CI builds them.
