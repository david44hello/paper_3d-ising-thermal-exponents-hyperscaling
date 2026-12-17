# Thermal Critical Exponents and Hyperscaling Proved for 3D Ising Magnets

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25316854](https://doi.org/10.5281/zenodo.25316854)  
**Hexagon:** [hexagon:2612.03280](https://hexagonmath.org/2612.03280)

This repository contains the frozen manuscript (`v2`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Thermal Critical Exponents and Hyperscaling Proved for 3D Ising Magnets*.

## Summary

We prove the existence of the correlation-length and susceptibility exponents of the nearest-neighbor Ising ferromagnet on the cubic lattice as the temperature decreases to criticality from above. If `Δ` and `E` are the spin dimension and the first positive even dimension in the critical conformal theory, then the exponential and second-moment lengths have exponent `1 / (3 - E)`, and the susceptibility has exponent `(3 - 2Δ) / (3 - E)`, strictly greater than one. We identify the critical nearest-neighbor energy correlation exponent as `2E`. We establish hyperscaling for every even magnetic derivative of the pressure and determine the magnetization and excess pressure exponents along every power-law approach in temperature and positive magnetic field from the disordered side. Starting from the zero-field critical scaling limit, the proof derives the temperature dependence directly from lattice correlations, without assuming a unique relevant even scalar, numerical conformal bootstrap data, or a near-critical scaling ansatz.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/3d_ising_thermal_exponents_hyperscaling_v2.pdf` | Frozen `v2` manuscript PDF (38 pages) |
| `paper/3d_ising_thermal_exponents_hyperscaling.tex` | Public LaTeX source for `v2` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`IsingThermal`, `30` mapped declarations across `16` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`30` mapped declarations: `18` proved directly and `12` proved given explicit model-estimate hypotheses, `0` custom axioms; infinite-volume Ising model and random-current estimates remain in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, the finite-graph calculations and deductive steps of the paper: the exponent relations in Theorem 1.1 (`γ > 1`, the hyperscaling identity, and the crossover); the finite-volume Lee–Yang circle theorem, pressure representation over roots, and even-order Taylor coefficients in Section 10.2; and the derivations of the thermal laws (`ξ`, `ξ₂`, `χ`), even magnetic response laws (1.1), and power-law field-path magnetization and pressure laws (1.2) from explicit hypotheses on the correlations, pressure derivatives, and magnetic response. The infinite-volume Ising model, random-current switching, the critical bond exponent `2E`, and the estimates derived from them remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
