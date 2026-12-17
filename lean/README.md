# Lean proofs: deductive steps of the thermal critical exponents and hyperscaling for the three-dimensional Ising model

This folder proves in Lean 4, with Lean's mathematical library, the deductive steps of the paper: the exponent relations of Theorem 1.1 (`γ > 1`, the hyperscaling identity, the crossover); the thermal laws `ξ = t^{−ν+o(1)}`, `ξ₂ = t^{−ν+o(1)}` and `χ = t^{−γ+o(1)}`; the response law (1.1) for every even magnetic derivative of the pressure, also from finite-graph pressures; the magnetization and pressure laws (1.2) along power-law paths; and, in finite volume, the Lee–Yang circle theorem, the pressure over its roots and the Taylor coefficients of every even order. Estimates that the paper takes from its references or derives from the infinite-volume Ising model and random currents enter as explicit hypotheses. Every theorem uses only Lean's three standard axioms. The infinite-volume Ising model, random-current switching and the estimates derived from them are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 30 distinct declarations across 30 mapped rows (7 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
