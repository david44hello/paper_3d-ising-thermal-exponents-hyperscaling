-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingThermal.Defs.Exponents
public import IsingThermal.Defs.Ising
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import IsingThermal.Proofs.LeeYangFactor
public import IsingThermal.Proofs.LeeYang
public import IsingThermal.Proofs.Algebra
public import IsingThermal.Proofs.Taylor
public import IsingThermal.Proofs.Finite
public import IsingThermal.Proofs.Calculus
public import IsingThermal.Proofs.Responses
public import IsingThermal.Proofs.PressureRoots
public import IsingThermal.Proofs.TaylorAll
public import IsingThermal.Proofs.PressureResponses
public import IsingThermal.Proofs.Thermal

/-!
# The paper's claims

One theorem per formalized claim of the paper, named by the paper's numbering.

The paper derives the thermal critical exponents of the three-dimensional Ising model from the
zero-field critical scaling limit, through random-current estimates on the lattice. Its
probabilistic constructions (infinite-volume Ising states, random currents and the switching
identities, the critical scaling limit, the screening, projection, regularity and joining estimates
of Sections 2–8, and the cumulant bounds of Section 10.1) are not formalized here: the
infinite-volume Ising model, random-current switching and the estimates derived from them are not
formalized. The rows below are the paper's own deductive steps, each proved for every input
satisfying the stated hypotheses. Each estimate that the paper takes from its references, or derives
from the unformalized constructions, enters (directly or through an estimate derived from it) as an
explicit hypothesis of the row that uses it.
-/

@[expose] public section

namespace IsingThermal

open Filter Topology Set

/-! ## Section 1: the exponents of Theorem 1.1 -/

/-- Theorem 1.1: for `1 < p < E < 3`, `ν = 1/(3 - E) > 0` and `γ = (3 - p)ν > 1`. -/
theorem thm_1_1_gamma_gt_one (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E) (hE : E < 3) :
    0 < nuExp E ∧ 1 < gammaExp Δ E :=
  thm_1_1_gamma_gt_one_proof Δ E hp hpE hE

/-- Theorem 1.1, the hyperscaling identity of exponents: `ν(2j y_h - 3) = jγ + 3(j - 1)ν`. Once the
response, susceptibility and length laws hold, this identity relates their exponents as
`|D_{2j}| = χ^j ξ^{3(j-1)+o(1)}`. -/
theorem thm_1_1_hyperscaling_identity (Δ E : ℝ) (j : ℕ) :
    respExp Δ E j = j * gammaExp Δ E + 3 * ((j : ℝ) - 1) * nuExp E :=
  thm_1_1_hyperscaling_identity_proof Δ E j

/-- Theorem 1.1, the crossover in (1.2) at `q = ν y_h`: `w(q) = qΔ/y_h` for `q ≤ ν y_h` and
`w(q) = q - γ` for `q ≥ ν y_h`. -/
theorem thm_1_1_crossover (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E) (hE : E < 3) (q : ℝ) :
    (q ≤ nuExp E * yh Δ → wExp Δ E q = q * Δ / yh Δ) ∧
      (nuExp E * yh Δ ≤ q → wExp Δ E q = q - gammaExp Δ E) :=
  thm_1_1_crossover_proof Δ E hp hpE hE q

/-- Section 1.2: if `K` is a symmetric positive semidefinite kernel with constant diagonal
`κ₀ > 0`, then `k(i, j) = 1 - K(i, j)/κ₀` has a square root satisfying the triangle inequality
(the paper's kernel is `χ²(1 - k(i - j))` with diagonal `χ²`). -/
theorem sec1_2_sqrt_k_triangle {ι : Type*} (K : ι → ι → ℝ) (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hsymm : ∀ i j, K i j = K j i)
    (hpsd : ∀ (s : Finset ι) (w : ι → ℝ), 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j)
    (hdiag : ∀ i, K i i = κ₀) (i j l : ι) :
    Real.sqrt (1 - K i l / κ₀) ≤ Real.sqrt (1 - K i j / κ₀) + Real.sqrt (1 - K j l / κ₀) :=
  sec1_2_sqrt_k_triangle_proof K κ₀ hκ₀ hsymm hpsd hdiag i j l

/-! ## Section 7: regularity -/

/-- Corollary 7.5 (the counting step): two nonnegative functions on `{1, …, n}` whose averages are
at most `θ ≤ ε/40`, `ε > 0`, are both at most `ε` at some common index. -/
theorem cor_7_5_common_index (n : ℕ) (hn : 1 ≤ n) (f g : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hg : ∀ k, 0 ≤ g k) (θ ε : ℝ) (hε : 0 < ε) (hθ : θ ≤ ε / 40)
    (hfm : (∑ k ∈ Finset.Icc 1 n, f k) / n ≤ θ) (hgm : (∑ k ∈ Finset.Icc 1 n, g k) / n ≤ θ) :
    ∃ k ∈ Finset.Icc 1 n, f k ≤ ε ∧ g k ≤ ε :=
  cor_7_5_common_index_proof n hn f g hf hg θ ε hε hθ hfm hgm

/-- Lemma 7.9 (the telescoping step): if `y₀ ≤ 0`, `y_N ≥ -L` and every increment satisfies
`(y_{k+1} - y_k)^+ ≤ c_k`, then the total variation is at most `2 ∑ c_k + L`. -/
theorem lemma_7_9_total_variation (N : ℕ) (y c : ℕ → ℝ) (L : ℝ) (hy0 : y 0 ≤ 0)
    (hyN : -L ≤ y N) (hc : ∀ k < N, y (k + 1) - y k ≤ c k) (hc0 : ∀ k < N, 0 ≤ c k) :
    ∑ k ∈ Finset.range N, |y (k + 1) - y k| ≤ 2 * ∑ k ∈ Finset.range N, c k + L :=
  lemma_7_9_total_variation_proof N y c L hy0 hyN hc hc0

/-! ## Section 9: from the joining estimate to the thermal laws -/

/-- Section 9: with `d = 3 - p` and `b₀ = 3 - 2p`, `a₀ = b₀/d < 1/2` for `1 < p < 3`. -/
theorem sec9_a0_lt_half (p : ℝ) (hp1 : 1 < p) (hp3 : p < 3) : (3 - 2 * p) / (3 - p) < 1 / 2 :=
  sec9_a0_lt_half_proof p hp1 hp3

/-- Section 9, integration of the differential inequalities: if `H > 0` is continuous on
`[β, β + τ]` and `H' ≥ K H^{1+κ}` on `(β, β + τ)` with `κ, τ > 0` (and any real `K`), then
`κ K τ ≤ H(β)^{-κ}`. -/
theorem sec9_ode_integration (H H' : ℝ → ℝ) (β τ K κ : ℝ) (hτ : 0 < τ) (hκ : 0 < κ)
    (hcont : ContinuousOn H (Icc β (β + τ)))
    (hderiv : ∀ x ∈ Ioo β (β + τ), HasDerivAt H (H' x) x)
    (hpos : ∀ x ∈ Icc β (β + τ), 0 < H x)
    (hlow : ∀ x ∈ Ioo β (β + τ), K * H x ^ (1 + κ) ≤ H' x) :
    κ * K * τ ≤ H β ^ (-κ) :=
  sec9_ode_integration_proof H H' β τ K κ hτ hκ hcont hderiv hpos hlow

/-- Section 9, the coarse polynomial bound: if `χ > 0` on `(β₀, β_c)` with
`χ' ≥ c χ^{2-a} / log(2 + χ)^C` there (`c > 0`, `a < 1`, `C ≥ 0`), then
`χ(β) ≤ B (β_c - β)^{-C'}` for some `B` and `C' > 0` and all `β < β_c` close to `β_c`. -/
theorem sec9_coarse_bound (χ χ' : ℝ → ℝ) (β₀ βc c a C : ℝ) (hβ : β₀ < βc) (hc : 0 < c)
    (ha : a < 1) (hC : 0 ≤ C) (hpos : ∀ x ∈ Ioo β₀ βc, 0 < χ x)
    (hderiv : ∀ x ∈ Ioo β₀ βc, HasDerivAt χ (χ' x) x)
    (hlow : ∀ x ∈ Ioo β₀ βc, c * χ x ^ (2 - a) / Real.log (2 + χ x) ^ C ≤ χ' x) :
    ∃ B C' : ℝ, 0 < C' ∧ ∀ᶠ β in 𝓝[<] βc, χ β ≤ B * (βc - β) ^ (-C') :=
  sec9_coarse_bound_proof χ χ' β₀ βc c a C hβ hc ha hC hpos hderiv hlow

/-- Section 9.1, equation (9.3): from (9.1) `I ≥ c_I A r^{-E-η}`, (9.2)
`O ≥ c_O χ² r^{-3ηb₀-η} H^{-a₀-η}`, the joining bound `χ² k ≥ c I O / A²` and `A ≤ r^{-p+η}`,
it follows that `k ≥ c c_I c_O r^{p-E-(3+3b₀)η} H^{-a₀-η}`. -/
theorem eq_9_3_full_response (I O A χ k H r c cI cO p E η b₀ a₀ : ℝ) (hr : 0 < r) (hA : 0 < A)
    (hχ : 0 < χ) (hH : 0 < H) (hc : 0 ≤ c) (hcI : 0 ≤ cI) (hcO : 0 ≤ cO)
    (hI : cI * A * r ^ (-E - η) ≤ I)
    (hO : cO * χ ^ 2 * r ^ (-3 * η * b₀ - η) * H ^ (-a₀ - η) ≤ O)
    (hk : c * I * O / A ^ 2 ≤ χ ^ 2 * k) (hAr : A ≤ r ^ (-p + η)) :
    c * cI * cO * r ^ (p - E - (3 + 3 * b₀) * η) * H ^ (-a₀ - η) ≤ k :=
  eq_9_3_full_response_proof I O A χ k H r c cI cO p E η b₀ a₀ hr hA hχ hH hc hcI hcO hI hO hk hAr

/-- Section 9.2: with `r = t^{-ν+α}`, i.e. `t = r^{-1/(ν-α)}`, one has
`t r^{1/ν} = r^{-α/(ν(ν-α))}`. -/
theorem sec9_2_scale_exponent (ν α r : ℝ) (hα : 0 < α) (hαν : α < ν) (hr : 0 < r) :
    r ^ (-1 / (ν - α)) * r ^ (1 / ν) = r ^ (-α / (ν * (ν - α))) :=
  sec9_2_scale_exponent_proof ν α r hα hαν hr

/-- Section 9.2, the contradiction: if the total loss `α/(ν(ν-α)) + lam` is less than `c κ`,
then for all large `r` the integrated inequality `t r^{1/ν - lam} ≤ C H^{-κ}` with
`t = r^{-1/(ν-α)}` fails whenever `H ≥ r^c`. -/
theorem sec9_2_contradiction (ν α lam c κ C : ℝ) (hα : 0 < α) (hαν : α < ν) (hκ : 0 < κ)
    (hC : 0 < C) (hloss : α / (ν * (ν - α)) + lam < c * κ) :
    ∃ r₀ : ℝ, ∀ r H : ℝ, r₀ ≤ r → r ^ c ≤ H →
      ¬ (r ^ (-1 / (ν - α)) * r ^ (1 / ν - lam) ≤ C * H ^ (-κ)) :=
  sec9_2_contradiction_proof ν α lam c κ C hα hαν hκ hC hloss

/-- Theorem 1.1 and Section 9.2, the thermal laws `ξ = t^{-ν+o(1)}` and `χ = t^{-γ+o(1)}` as a
deduction from abstract inputs. Here `χ` and `ξ` are functions of `β`, `t = β_c - β`, `U r` is the
critical unit `U_r = r^{3-p+o(1)}` of (1.4), `b₀ = 3 - 2p`, `a₀ = b₀/(3 - p)`, and `r = t^{-ν+α}` is
the scale of Section 9.2 (without rounding). The inputs are:
* `χ > 0` is differentiable with `χ' ≥ 0` on `(β₀, β_c)`, and the coarse bound `χ ≤ B t^{-C'}`
  (the conclusion of `sec9_coarse_bound`);
* the response inequality of Section 9.2 (from (1.10) and (9.3)): for every `c_*, C_* > 0` and every
  small `η > 0` there is `c > 0` such that for every `α ∈ (0, ν/2)`, for small `t`, at every
  `β' ∈ [β, β + t/2]` with `H = χ(β')/U_r ≥ r^{c_*}` and `χ(β') ≤ r^{C_*}`,
  `H' = χ'(β')/U_r ≥ c U_r r^{p-E-(3+3b₀)η} H^{2-a₀-η}`;
* the tail bound from (6.2): `ξ ≤ C r max(1, H)` at `β` for small `t`, for every `α ∈ (0, ν/2)`;
* the lower bounds (4.2): `ξ ≥ t^{-ν+o(1)}` and `χ ≥ t^{-γ+o(1)}`. -/
theorem thm_1_1_thermal_laws (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E) (hE : E < 3)
    (β₀ βc : ℝ) (hβ : β₀ < βc) (χ χ' ξ U : ℝ → ℝ)
    (hχpos : ∀ β ∈ Ioo β₀ βc, 0 < χ β)
    (hderiv : ∀ β ∈ Ioo β₀ βc, HasDerivAt χ (χ' β) β)
    (hmono : ∀ β ∈ Ioo β₀ βc, 0 ≤ χ' β)
    (hU : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in atTop,
      r ^ (3 - pExp Δ - δ) ≤ U r ∧ U r ≤ r ^ (3 - pExp Δ + δ))
    (hcoarse : ∃ B C' : ℝ, 0 < C' ∧ ∀ᶠ β in 𝓝[<] βc, χ β ≤ B * (βc - β) ^ (-C'))
    (hresp : ∀ cs Cs : ℝ, 0 < cs → 0 < Cs → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 < α → α < nuExp E / 2 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ β' ∈ Icc (βc - t) (βc - t / 2),
          (t ^ (-nuExp E + α)) ^ cs ≤ χ β' / U (t ^ (-nuExp E + α)) →
          χ β' ≤ (t ^ (-nuExp E + α)) ^ Cs →
          c * U (t ^ (-nuExp E + α)) *
              (t ^ (-nuExp E + α)) ^ (pExp Δ - E - (3 + 3 * (3 - 2 * pExp Δ)) * η) *
              (χ β' / U (t ^ (-nuExp E + α))) ^
                (2 - (3 - 2 * pExp Δ) / (3 - pExp Δ) - η) ≤
            χ' β' / U (t ^ (-nuExp E + α)))
    (htail : ∃ C : ℝ, ∀ α : ℝ, 0 < α → α < nuExp E / 2 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ξ (βc - t) ≤ C * t ^ (-nuExp E + α) *
        max 1 (χ (βc - t) / U (t ^ (-nuExp E + α))))
    (hξlow : PowerLawGE (fun t => ξ (βc - t)) (-nuExp E))
    (hχlow : PowerLawGE (fun t => χ (βc - t)) (-gammaExp Δ E)) :
    PowerLaw (fun t => ξ (βc - t)) (-nuExp E) ∧ PowerLaw (fun t => χ (βc - t)) (-gammaExp Δ E) :=
  thm_1_1_thermal_laws_proof Δ E hp hpE hE β₀ βc hβ χ χ' ξ U hχpos hderiv hmono hU hcoarse hresp htail hξlow hχlow

/-- Theorem 1.1 and Section 9.2, the second-moment length: if the second moment
`N = ∑ |z|² G(z)` is `t^{-(5-p)ν+o(1)}` and `χ = t^{-γ+o(1)}`, then
`ξ₂ = √(N / (6χ)) = t^{-ν+o(1)}`. -/
theorem thm_1_1_second_moment_length (Δ E : ℝ) (N χ : ℝ → ℝ) (hN : PowerLaw N (-((5 - pExp Δ) * nuExp E)))
    (hχ : PowerLaw χ (-gammaExp Δ E)) :
    PowerLaw (fun t => Real.sqrt (N t / (6 * χ t))) (-nuExp E) :=
  thm_1_1_second_moment_length_proof Δ E N χ hN hχ

/-! ## Section 10.2: the fourth derivative and all higher orders -/

/-- Section 10.2, the Lee–Yang edge factor: for real `0 ≤ λ < 1` and complex `u`,
`|1 + λu|² - |λ + u|² = (1 - λ²)(1 - |u|²)`; hence `1 + λ(u + v) + uv ≠ 0` on the open
unit bidisk. -/
theorem sec10_2_edge_factor (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (∀ u : ℂ, ‖1 + lam * u‖ ^ 2 - ‖lam + u‖ ^ 2 = (1 - lam ^ 2) * (1 - ‖u‖ ^ 2)) ∧
      ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → 1 + lam * (u + v) + u * v ≠ 0 :=
  sec10_2_edge_factor_proof lam h0 h1

/-- Section 10.2, the Asano contraction: if `A + Bu + Cv + Duv ≠ 0` on the open unit bidisk, then
`A ≠ 0`, `|D| ≤ |A|`, and `A + Dw ≠ 0` on the open unit disk. -/
theorem sec10_2_asano_contraction (A B C D : ℂ)
    (h : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → A + B * u + C * v + D * u * v ≠ 0) :
    A ≠ 0 ∧ ‖D‖ ≤ ‖A‖ ∧ ∀ w : ℂ, ‖w‖ < 1 → A + D * w ≠ 0 :=
  sec10_2_asano_contraction_proof A B C D h

/-- Section 10.2, the finite circle theorem: for the ferromagnet on a finite graph with
`λ = e^{-2β} ∈ [0, 1)`, the partition function, after extraction of a nonvanishing exponential, is
the polynomial `Z(z) = ∑_{A ⊆ V} z^{|A|} λ^{|∂A|}` in `z = e^{-2h}`, where `|∂A|` counts the edges
with one end in `A` and one outside; every zero of `Z` has modulus one. -/
theorem sec10_2_finite_lee_yang {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∀ w : ℂ, (∑ A ∈ (Finset.univ : Finset V).powerset,
      w ^ A.card * (lam : ℂ) ^ (G.edgeFinset.filter fun e =>
        ¬ (e.toFinset ⊆ A) ∧ ¬ (e.toFinset ⊆ Aᶜ)).card) = 0 → ‖w‖ = 1 :=
  sec10_2_finite_lee_yang_proof G lam h0 h1

/-- Section 10.2: the finite moments `a_j = n⁻¹ ∑_l x_l^{-j}` of positive numbers `x_l` are
log-convex: `a_j² ≤ a_{j-1} a_{j+1}` for `j ≥ 1`. -/
theorem sec10_2_moments_logconvex (n : ℕ) (x : Fin n → ℝ) (hx : ∀ l, 0 < x l) (j : ℕ)
    (hj : 1 ≤ j) :
    ((∑ l, (x l)⁻¹ ^ j) / n) ^ 2 ≤
      ((∑ l, (x l)⁻¹ ^ (j - 1)) / n) * ((∑ l, (x l)⁻¹ ^ (j + 1)) / n) :=
  sec10_2_moments_logconvex_proof n x hx j hj

/-- Section 10.2: log-convexity passes to the limit of the finite moments. -/
theorem sec10_2_logconvex_limit {ι : Type*} (L : Filter ι) [L.NeBot] (aΛ : ι → ℕ → ℝ)
    (a : ℕ → ℝ) (hlim : ∀ j, Tendsto (fun Λ => aΛ Λ j) L (𝓝 (a j)))
    (hlc : ∀ j, 1 ≤ j → ∀ᶠ Λ in L, aΛ Λ j ^ 2 ≤ aΛ Λ (j - 1) * aΛ Λ (j + 1)) (j : ℕ)
    (hj : 1 ≤ j) : a j ^ 2 ≤ a (j - 1) * a (j + 1) :=
  sec10_2_logconvex_limit_proof L aΛ a hlim hlc j hj

/-- Section 10.2: a positive sequence `a_1, a_2, …`, log-convex from index 2 on, satisfies
`a_j ≥ a_1 (a_2/a_1)^{j-1}`. -/
theorem sec10_2_logconvex_lower (a : ℕ → ℝ) (ha : ∀ j, 1 ≤ j → 0 < a j)
    (hlc : ∀ j, 2 ≤ j → a j ^ 2 ≤ a (j - 1) * a (j + 1)) (j : ℕ) (hj : 1 ≤ j) :
    a 1 * (a 2 / a 1) ^ (j - 1) ≤ a j :=
  sec10_2_logconvex_lower_proof a ha hlc j hj

/-- Section 10.2, the low Taylor coefficients: for `x > 0` and
`g(h) = ½ log(1 + sinh² h / x)`, `g''(0) = 1/x` and `g''''(0) = 4/x - 6/x²` (one summand; the
paper averages over the roots to get `D₂ = a₁` and `D₄ = 4a₁ - 6a₂`). -/
theorem sec10_2_taylor_low (x : ℝ) (hx : 0 < x) :
    iteratedDeriv 2 (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) 0 = 1 / x ∧
      iteratedDeriv 4 (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) 0 = 4 / x - 6 / x ^ 2 :=
  sec10_2_taylor_low_proof x hx

/-- Section 10.2, the Taylor coefficients in every order: for every `j ≥ 1` there are coefficients
`c_k` (`1 ≤ k ≤ j`), independent of `x`, with `c_j = (-1)^{j-1}(2j)!/(2j)`, such that for every
`x > 0` the `2j`-th derivative at `0` of `g(h) = ½ log(1 + sinh² h / x)` is `∑_{k=1}^{j} c_k x^{-k}`.
This is one summand; the paper averages over the roots to get `D_{2j} = ∑_k c_k a_k` with leading
coefficient `(-1)^{j-1}(2j)!/(2j)`. -/
theorem sec10_2_taylor_coefficients (j : ℕ) (hj : 1 ≤ j) :
    ∃ c : ℕ → ℝ, c j = (-1) ^ (j - 1) * ((2 * j).factorial : ℝ) / (2 * j) ∧
      ∀ x : ℝ, 0 < x →
        iteratedDeriv (2 * j) (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) 0 =
          ∑ k ∈ Finset.Icc 1 j, c k * x⁻¹ ^ k :=
  sec10_2_taylor_coefficients_proof j hj

/-- Section 10.2, the pressure over the Lee–Yang roots: for the Ising model on a finite graph with
`n` vertices and `β > 0` there are `x_1, …, x_n ∈ (0, 1]` such that for every real `h`
`P_Λ(β, h) - P_Λ(β, 0) = (2n)^{-1} ∑_l log(1 + sinh² h / x_l)`, where `P_Λ = n^{-1} log Z_Λ`. -/
theorem sec10_2_pressure_roots {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (β : ℝ) (hβ : 0 < β) :
    ∃ x : Fin (Fintype.card V) → ℝ, (∀ l, 0 < x l ∧ x l ≤ 1) ∧ ∀ h : ℝ,
      (logPartition G β h - logPartition G β 0) / Fintype.card V =
        (∑ l, Real.log (1 + Real.sinh h ^ 2 / x l)) / (2 * Fintype.card V) :=
  sec10_2_pressure_roots_proof G β hβ

/-- Section 10.2, triangular inversion: suppose `D_j = ∑_{k=1}^{j} c_{jk} a_k` with
`(-1)^{j-1} c_{jj} > 0`, the exponents `e_j` strictly increase, `|D_j| ≤ t^{-e_j+o(1)}` and
`a_j ≥ t^{-e_j+o(1)}` for every `j ≥ 1`. Then `a_j = t^{-e_j+o(1)}` and
`(-1)^{j-1} D_j = t^{-e_j+o(1)}` for every `j ≥ 1`. -/
theorem sec10_2_triangular (a D : ℕ → ℝ → ℝ) (c : ℕ → ℕ → ℝ) (e : ℕ → ℝ)
    (hD : ∀ j, 1 ≤ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), D j t = ∑ k ∈ Finset.Icc 1 j, c j k * a k t)
    (hsign : ∀ j, 1 ≤ j → 0 < (-1 : ℝ) ^ (j - 1) * c j j) (he : StrictMono e)
    (hDup : ∀ j, 1 ≤ j → PowerLawLE (fun t => |D j t|) (-e j))
    (hlow : ∀ j, 1 ≤ j → PowerLawGE (a j) (-e j)) (j : ℕ) (hj : 1 ≤ j) :
    PowerLaw (a j) (-e j) ∧ PowerLaw (fun t => (-1 : ℝ) ^ (j - 1) * D j t) (-e j) :=
  sec10_2_triangular_proof a D c e hD hsign he hDup hlow j hj

/-- Theorem 1.1, equation (1.1), as a deduction from abstract inputs: `D j t` stands for the paper's
`D_{2j} = ∂_h^{2j} P(β, 0)` at `t = β_c - β` (an abstract sequence here, not defined from a pressure),
and `a j t` for the limits of the root moments. Assume `D j = ∑_{k ≤ j} c_{jk} a_k`,
`(-1)^{j-1} c_{jj} > 0`, `a_j > 0`, `a` log-convex from index 2, `a 1 = χ = t^{-γ+o(1)}`,
`-D 2 ≥ t^{-ν(4y_h-3)+o(1)}` (the fourth response) and `|D j| ≤ t^{-ν(2jy_h-3)+o(1)}` for all `j`.
Then `(-1)^{j-1} D j = t^{-ν(2jy_h-3)+o(1)}` for every `j ≥ 1`. -/
theorem thm_1_1_responses (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E) (hE : E < 3)
    (a D : ℕ → ℝ → ℝ) (c : ℕ → ℕ → ℝ)
    (hD : ∀ j, 1 ≤ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), D j t = ∑ k ∈ Finset.Icc 1 j, c j k * a k t)
    (hsign : ∀ j, 1 ≤ j → 0 < (-1 : ℝ) ^ (j - 1) * c j j)
    (hapos : ∀ j, 1 ≤ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a j t)
    (hlc : ∀ j, 2 ≤ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), a j t ^ 2 ≤ a (j - 1) t * a (j + 1) t)
    (hχ : PowerLaw (a 1) (-gammaExp Δ E))
    (hD4 : PowerLawGE (fun t => -D 2 t) (-respExp Δ E 2))
    (hDup : ∀ j, 1 ≤ j → PowerLawLE (fun t => |D j t|) (-respExp Δ E j)) (j : ℕ) (hj : 1 ≤ j) :
    PowerLaw (fun t => (-1 : ℝ) ^ (j - 1) * D j t) (-respExp Δ E j) :=
  thm_1_1_responses_proof Δ E hp hpE hE a D c hD hsign hapos hlc hχ hD4 hDup j hj

/-- Theorem 1.1, equation (1.1), from finite-graph pressures. For all sufficiently small
positive `t`, suppose the `2j`-th field derivatives at zero of the pressures per site at
`β = β_c - t` converge to `D j t` along a sequence of finite nonempty graphs (so `D j` stands for
the paper's `D_{2j}`). Suppose `D 1` has the susceptibility power, `-D 2` satisfies the
fourth-order lower bound, and the absolute even responses satisfy the power upper bounds. Then
every even response has the stated power and eventual sign. The limiting moments, their
log-convexity and the triangular relations are deduced from the finite graphs. -/
theorem thm_1_1_responses_from_pressure (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E)
    (hE : E < 3) (βc : ℝ) (hβc : 0 < βc)
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (G : (n : ℕ) → SimpleGraph (Fin (m n))) [∀ n, Fintype (G n).edgeSet]
    (D : ℕ → ℝ → ℝ)
    (hlim : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun n => iteratedDeriv (2 * j)
        (fun h => logPartition (G n) (βc - t) h / m n) 0) atTop (𝓝 (D j t)))
    (hχ : PowerLaw (D 1) (-gammaExp Δ E))
    (hD4 : PowerLawGE (fun t => -D 2 t) (-respExp Δ E 2))
    (hDup : ∀ j, 1 ≤ j → PowerLawLE (fun t => |D j t|) (-respExp Δ E j)) (j : ℕ) (hj : 1 ≤ j) :
    PowerLaw (fun t => (-1 : ℝ) ^ (j - 1) * D j t) (-respExp Δ E j) :=
  thm_1_1_responses_from_pressure_proof Δ E hp hpE hE βc hβc m hm G D hlim hχ hD4 hDup j hj

/-! ## Section 10.3: positive fields on a power scale -/

/-- Section 10.3: `1 - (3 - 2Δ)/y_h = Δ/y_h`, and the magnetization exponent reached by the scale
`l = t^{-b}` as `b ↑ min(ν, q/y_h)` is `q - min(ν, q/y_h)(3 - p) = w(q)`. -/
theorem sec10_3_path_exponent (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E) (hE : E < 3)
    (q : ℝ) :
    1 - (3 - 2 * Δ) / yh Δ = Δ / yh Δ ∧
      q - min (nuExp E) (q / yh Δ) * (3 - pExp Δ) = wExp Δ E q :=
  sec10_3_path_exponent_proof Δ E hp hpE hE q

/-- Section 10.3: if `P' = m` on `(0, h)`, `P` is continuous on `[0, h]`, and `m ≥ 0` is
nondecreasing on `[0, h]`, then `(h/2) m(h/2) ≤ P(h) - P(0) ≤ h m(h)`. -/
theorem sec10_3_pressure_increment (P m : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (hcont : ContinuousOn P (Icc 0 h)) (hderiv : ∀ x ∈ Ioo 0 h, HasDerivAt P (m x) x)
    (hm0 : ∀ x ∈ Icc 0 h, 0 ≤ m x) (hmono : MonotoneOn m (Icc 0 h)) :
    h / 2 * m (h / 2) ≤ P h - P 0 ∧ P h - P 0 ≤ h * m h :=
  sec10_3_pressure_increment_proof P m h hh hcont hderiv hm0 hmono

/-- Theorem 1.1, equation (1.2), the magnetization: along `h = t^{q+o(1)}`, `q > 0`, if
`m ≤ hχ` with `χ = t^{-γ+o(1)}`, `m ≤ h^{Δ/y_h+o(1)}`, and `m ≥ t^{q-b(3-p)+o(1)}` for every
`0 < b < min(ν, q/y_h)`, then `m = t^{w(q)+o(1)}`. -/
theorem thm_1_1_magnetization_path (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E) (hE : E < 3)
    (q : ℝ) (hq : 0 < q) (hf χ m : ℝ → ℝ) (hh : PowerLaw hf q)
    (hχ : PowerLaw χ (-gammaExp Δ E))
    (hup1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), m t ≤ hf t * χ t)
    (hup2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), m t ≤ hf t ^ (Δ / yh Δ - ε))
    (hlow : ∀ b : ℝ, 0 < b → b < min (nuExp E) (q / yh Δ) →
      PowerLawGE m (q - b * (3 - pExp Δ))) :
    PowerLaw m (wExp Δ E q) :=
  thm_1_1_magnetization_path_proof Δ E hp hpE hE q hq hf χ m hh hχ hup1 hup2 hlow

/-- Theorem 1.1, equation (1.2), the pressure: if `∂_h P = m` with `m ≥ 0` nondecreasing in `h`,
`h = t^{q+o(1)}`, and `m(β, h) = t^{w+o(1)}`, `m(β, h/2) = t^{w+o(1)}`, then
`P(β, h) - P(β, 0) = t^{q+w+o(1)}`. -/
theorem thm_1_1_pressure_path (q w : ℝ) (hf : ℝ → ℝ) (m P : ℝ → ℝ → ℝ)
    (hcont : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn (P t) (Icc 0 (hf t)))
    (hderiv : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioo 0 (hf t), HasDerivAt (P t) (m t x) x)
    (hm0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc 0 (hf t), 0 ≤ m t x)
    (hmono : ∀ᶠ t in 𝓝[>] (0 : ℝ), MonotoneOn (m t) (Icc 0 (hf t)))
    (hh : PowerLaw hf q) (hm : PowerLaw (fun t => m t (hf t)) w)
    (hm2 : PowerLaw (fun t => m t (hf t / 2)) w) :
    PowerLaw (fun t => P t (hf t) - P t 0) (q + w) :=
  thm_1_1_pressure_path_proof q w hf m P hcont hderiv hm0 hmono hh hm hm2

end IsingThermal
