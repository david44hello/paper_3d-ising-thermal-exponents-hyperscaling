# What is proved, and what is outside the formalization

The paper proves that the correlation lengths and the susceptibility of the nearest-neighbour Ising ferromagnet on `ℤ³` have power laws as the temperature decreases to criticality, with exponents `ν = 1/(3 − E)` and `γ = (3 − 2Δ)ν > 1` given by the spin dimension `Δ` and the first positive spin-even dimension `E` of the critical limit (Theorem 1.1). It also proves the hyperscaling law (1.1) for every even magnetic derivative of the pressure and the magnetization and pressure laws (1.2) along power-law paths in temperature and field. The proofs use infinite-volume Ising states, random currents and their switching identities, and the critical scaling limit. The infinite-volume Ising model, random-current switching and the estimates derived from them are not formalized here.

This folder proves the paper's deductive steps: the steps where the paper turns its estimates into the stated exponents and laws, and the finite-volume algebra of Section 10.2. An estimate that the paper takes from its references or derives from the unformalized constructions enters the Lean statement as an explicit hypothesis. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the paper's main claims and selected proof steps, each with its Lean theorem or the reason it is not formalized.

## How the paper's objects are written in Lean

- **Exponents** (`IsingThermal/Defs/Exponents.lean`). `pExp Δ = 2Δ` (the paper's `p`), `yh Δ = 3 − Δ`, `nuExp E = 1/(3 − E)`, `gammaExp Δ E = (3 − p)ν`, `respExp Δ E j = ν(2j y_h − 3)` and `wExp Δ E q = max(q − γ, qΔ/y_h)`.
- **Power laws.** All exponent statements of the paper are logarithmic. `PowerLaw f e` says `f(t) = t^{e+o(1)}` as `t ↓ 0`: for every `ε > 0`, eventually `t^{e+ε} ≤ f(t) ≤ t^{e−ε}`. `PowerLawLE` and `PowerLawGE` are its two halves. Here `t = β_c − β`, and `t ↓ 0` is the filter `𝓝[>] 0`.
- **The finite-volume model** (`IsingThermal/Defs/Ising.lean`). `logPartition G β h` is `log Z_Λ(β, h)` on a finite simple graph `G`, with the fair-sign reference measure `2^{−|Λ|}`; a spin configuration is encoded by its set of minus spins.
- **Thermodynamic quantities.** The susceptibility `χ`, the lengths `ξ` and `ξ₂`, the magnetization `m`, the pressure `P`, the even responses `D_{2j}` and the critical unit `U_r` are real functions; the estimates that the paper proves for them with the Ising machinery are hypotheses of the rows that use them. In `thm_1_1_responses` and `thm_1_1_responses_from_pressure`, `D j` stands for the paper's `D_{2j} = ∂_h^{2j} P(β, 0)`.

## What is proved

These algebraic, analytic and finite-graph results use only Lean's three standard axioms, with the hypotheses stated for each lemma:

- **Theorem 1.1, exponents:** for `1 < p < E < 3`, `ν > 0` and `γ > 1`; the hyperscaling identity of exponents `ν(2j y_h − 3) = jγ + 3(j − 1)ν`; the crossover of (1.2) at `q = ν y_h`.
- **Section 9:** `a₀ = (3 − 2p)/(3 − p) < 1/2`; the integration of `H' ≥ K H^{1+κ}`; the scale identity `t r^{1/ν} = r^{−α/(ν(ν−α))}` for `r = t^{−ν+α}`; the contradiction of Section 9.2, a general incompatibility lemma under the displayed loss bound, applied to the integrated inequality.
- **Section 10.2:** the Lee–Yang edge factor, the Asano contraction and the finite circle theorem (all zeros of the partition polynomial in `z = e^{−2h}` have modulus one, for every finite simple graph with `0 ≤ λ < 1`); the pressure over the roots at `β > 0`, `P_Λ(β, h) − P_Λ(β, 0) = (2n)^{−1} ∑_l log(1 + sinh² h / x_l)` with `x_l ∈ (0, 1]`; the Taylor coefficients of one summand `½ log(1 + sinh² h / x)` in every even order, with leading coefficient `(−1)^{j−1}(2j)!/(2j)`, and the low coefficients `1`, `4`, `−6` (the averaging over the roots is done inside `thm_1_1_responses_from_pressure`); log-convexity of the finite moments and, when the finite moments converge, of their limits; `a_j ≥ a₁(a₂/a₁)^{j−1}`; and the triangular inversion of leading orders (a general lemma).
- **Section 10.3:** `1 − (3 − 2Δ)/y_h = Δ/y_h`, `q − min(ν, q/y_h)(3 − p) = w(q)`, and `(h/2) m(h/2) ≤ P(h) − P(0) ≤ h m(h)` when `P` is continuous on `[0, h]` and `P' = m ≥ 0` is nondecreasing (a general lemma).

Given the paper's estimates as explicit hypotheses:

- **Theorem 1.1, the thermal laws:** `ξ = t^{−ν+o(1)}` and `χ = t^{−γ+o(1)}`, from `χ > 0` differentiable with `χ' ≥ 0`, the critical unit `U_r = r^{3−p+o(1)}`, the coarse bound, the response inequality of Section 9.2 (from (1.10) and (9.3)), the tail bound from (6.2) and the lower bounds (4.2). Neither two-sided law is assumed.
- **Theorem 1.1, the second-moment length:** `ξ₂ = t^{−ν+o(1)}`, from the power laws of the second moment and of `χ`.
- **Theorem 1.1, equation (1.1):** `(−1)^{j−1} D_{2j} = t^{−ν(2j y_h − 3)+o(1)}` for every `j ≥ 1`, from `χ = t^{−γ+o(1)}`, the fourth-order lower bound and the upper bounds on `|D_{2j}|`, and either an abstract triangular moment expansion (`thm_1_1_responses`) or the convergence of the even field derivatives of finite-graph pressures (`thm_1_1_responses_from_pressure`, where the moments, their log-convexity and the triangular relations are deduced).
- **Theorem 1.1, equation (1.2):** `m(β, h) = t^{w(q)+o(1)}` along `h = t^{q+o(1)}`, from `χ = t^{−γ+o(1)}`, `m ≤ hχ`, `m ≤ h^{Δ/y_h+o(1)}` and the tilted lower bounds; and `P(β, h) − P(β, 0) = t^{q+w(q)+o(1)}` at the same temperature, from `P` continuous in `h`, `∂_h P = m ≥ 0` nondecreasing in `h` and the magnetization law at `h` and `h/2`.
- **Section 9:** the coarse bound `χ ≤ B t^{−C'}` from `χ' ≥ cχ^{2−a}/log(2 + χ)^C`; the exponent bookkeeping of (9.3).
- **Sections 1.2 and 7:** the triangle inequality for `√k` from a positive semidefinite kernel with constant diagonal; the counting step of Corollary 7.5; the telescoping step of Lemma 7.9.

The scale `r = t^{−ν+α}` of Section 9.2 is taken without rounding. For large `r`, with `R = ⌊r⌋`, one has `R ≤ r ≤ 2R`, so the rounded and unrounded scales change the bounds only by constant factors.

## Where a Lean proof takes another route

- **Section 10.2, Taylor coefficients in every order.** The paper reads the coefficients off the power series of `log(1 + u sinh² h)`; the Lean proof expands the first derivative as a finite geometric sum and applies the Leibniz rule to `sinh(h)^m` times a smooth factor.
- **Section 1.2, the triangle inequality for `√k`.** The paper uses the Gram representation of the kernel; the Lean proof evaluates the positive semidefinite form on three points and uses the discriminant of the resulting quadratic.

## What is outside the formalization

- The bounds `1 < p < E < 2.71` and `p < 3/2` of Theorem 1.1, which rest on the critical scaling limit and on Proposition 3.1.
- The critical bond covariance exponent `2E` (Proposition 3.6).
- Sections 2–8 as statements about the Ising model: screening, the even energy, the first loss, projection, the coarse response, regularity and the joining estimate.
- The susceptibility derivative (1.10), the cumulant bounds and sum rule of Section 10.1, and the upper bounds on `|D_{2j}|` and the fourth-cumulant lower bound of Section 10.2.
- The inputs from the cited works: the critical scaling limit and its bounds, the correlation inequality with external fields, uniqueness through criticality, and sharpness of the phase transition.

## How this release was checked

- `bash scripts/check.sh` exits with the three lines shown in [README.md](README.md).
- For each of the 30 theorems, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` (see [AUDIT.md](AUDIT.md) for all 30; `PrintAxioms.lean` prints ten of them). For the theorems with the paper's estimates as hypotheses, this concerns the deduction; the hypotheses themselves are not proved.
- Lean's kernel replay re-checked the safe declarations of the proof library.
- The exported declarations were checked again in seven checker runs, and all seven passed: Lean's kernel in default and paranoid mode, Lean4Lean, con-leche, con-ron, and NanoDa (the bundled version and version 0.4.32, two runs of one implementation).
- `lake comparator`, in standard mode, in `--paranoid` mode, and in standard mode with NanoDa 0.4.32, ended with `Your solution is okay!` each time.
