# Thermal Critical Exponents and Hyperscaling Proved for 3D Ising Magnets

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** `v4` (2026-12-22, 22:55 UTC). First version December 17, 2026, 06:06 UTC.
**Preprint:** [Zenodo (`v4`)](https://doi.org/10.5281/zenodo.25546162) · [latest version (Zenodo)](https://doi.org/10.5281/zenodo.25316854) · [Hexagon 2612.03280](https://hexagonmath.org/2612.03280) · [MathPreprints XKKUA.DRHMO](https://mathpreprints.org/XKKUA.DRHMO)
**GitHub release tag:** [`v4`](https://github.com/david44hello/paper_3d-ising-thermal-exponents-hyperscaling/tree/v4) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_3d-ising-thermal-exponents-hyperscaling/tree/main/timestamps)

[Read the `v4` paper](paper/3d_ising_thermal_exponents_hyperscaling_v4.pdf) · [`v4` LaTeX source](paper/3d_ising_thermal_exponents_hyperscaling_v4.tex)

## Abstract

As a magnet cools to its critical temperature, its correlation length and response to a weak magnetic field diverge. For the nearest-neighbor Ising ferromagnet on the cubic lattice, we prove that both follow power laws on a logarithmic scale, and we find the exponents. Let Δ be the dimension of the spin in the critical theory, and E the lowest positive dimension that is even under a spin flip. Then the correlation length has exponent 1/(3-E) and the susceptibility has exponent (3-2Δ)/(3-E), strictly greater than the mean-field value one. At criticality the energy correlations decay with exponent 2E. We prove hyperscaling for every even magnetic derivative of the pressure at zero field, and we find the exponents of the magnetization and of the field-dependent part of the pressure along every power-law path above the critical temperature. We build on the construction of the critical scaling limit (preprint, Hexagon 2612.02399) and assume neither a scaling ansatz nor numerical input.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-ising-thermal-exponents-hyperscaling/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32). 18 of 30 checked statements are proved as general statements, for all real p=2Δ and E with 1<p<E<3 where these occur (the inequality γ>1, the hyperscaling identity and the crossover value of Theorem 1.1 as statements about exponents, four steps of Section 9, the finite-graph Lee–Yang theorem with the pressure formula, Taylor coefficients, moment inequalities and triangular inversion of Section 10.2, and two steps of Section 10.3), and 12 (the laws for ξ, ξ₂, χ, the even derivatives, the magnetization and the pressure in Theorem 1.1, and steps of Sections 1.2, 7, 9 and 10.2) are proved from explicit hypotheses, namely the estimates for the Ising model that this paper proves by hand or cites, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The infinite-volume Ising model, random currents, the estimates of Sections 2–8 and 10.1, the lattice bounds used in Sections 9, 10.2 and 10.3, the bounds 1<p<E<2.71 and the energy exponent 2E are not formalized in Lean, so Theorem 1.1 is not formalized as stated.

## Contents

- `paper/3d_ising_thermal_exponents_hyperscaling_v4.pdf` — the paper, version `v4` (49 pages; MD5 `4c5f612ca19be65bd50341db40881c6f`)
- `paper/3d_ising_thermal_exponents_hyperscaling_v4.tex` — LaTeX source, one file (MD5 `f69cbfac89dd2936fe75d0f41a5607f0`)
- `lean/` — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization, unchanged from `v2`; see [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv). The column `paper_lines` of `CLAIM_MAP.tsv` counts lines of the [`v2` LaTeX source](https://github.com/david44hello/paper_3d-ising-thermal-exponents-hyperscaling/blob/v2/paper/3d_ising_thermal_exponents_hyperscaling.tex). The theorem, equation and section numbers there are the same in `v4`.
- `comparator/` — `lake comparator` challenge, unchanged from `v2`; see [`comparator/README.md`](comparator/README.md)
- `CITATION.cff` — citation metadata
- `SHA256SUMS` — checksums of the files in this repository (without `timestamps/`)

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization, comparator configuration and repository documentation: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (34 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 10:10:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981159** (`2026-12-22 10:29:32 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-22 22:55:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981244** (`2026-12-22 23:46:30 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
