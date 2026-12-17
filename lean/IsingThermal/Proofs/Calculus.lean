-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingThermal.Defs.Exponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Calculus steps: differential inequalities, increments and power-law algebra

* integration of the differential inequality `H' ≥ K H^{1+κ}`;
* the coarse polynomial bound for a positive function with `χ' ≥ c χ^{2-a} / log(2 + χ)^C`;
* the two-sided increment bound for a function whose derivative is nonnegative and nondecreasing;
* the product rule for logarithmic power laws along a path, and the square-root-of-a-ratio rule.
-/

@[expose] public section

namespace IsingThermal

open Filter Topology Set

/-! ## Auxiliary lemmas for logarithmic power laws -/

/-- For `s, c > 0`, eventually `t^s ≤ c` as `t ↓ 0`. -/
lemma calculus_eventually_rpow_le (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ s ≤ c := by
  have h : Tendsto (fun t : ℝ => t ^ s) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
    rw [Real.zero_rpow hs.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact h.eventually (ge_mem_nhds hc)

/-- A function bounded below by a power law is eventually positive. -/
lemma calculus_eventually_pos_of_GE {f : ℝ → ℝ} {e : ℝ} (hf : PowerLawGE f e) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  filter_upwards [hf 1 one_pos, self_mem_nhdsWithin] with t ht htpos
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos htpos _) ht

/-- `√(N / (6χ)) = t^{(a-b)/2 + o(1)}` when `N = t^{a + o(1)}` and `χ = t^{b + o(1)}`. -/
lemma calculus_sqrt_ratio_powerLaw (N χ : ℝ → ℝ) (a b : ℝ) (hN : PowerLaw N a)
    (hχ : PowerLaw χ b) :
    PowerLaw (fun t => Real.sqrt (N t / (6 * χ t))) ((a - b) / 2) := by
  have hNpos := calculus_eventually_pos_of_GE hN.2
  have hχpos := calculus_eventually_pos_of_GE hχ.2
  constructor
  · intro ε hε
    filter_upwards [hNpos, hχpos, hN.1 ε hε, hχ.2 ε hε, self_mem_nhdsWithin]
      with t hN0 hχ0 hNle hχge ht
    have ht' : (0 : ℝ) < t := ht
    rw [Real.sqrt_le_iff]
    refine ⟨Real.rpow_nonneg ht'.le _, ?_⟩
    have hsq : (t ^ ((a - b) / 2 - ε)) ^ 2 = t ^ (a - ε) / t ^ (b + ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht'.le, ← Real.rpow_sub ht']
      congr 1
      push_cast
      ring
    rw [hsq]
    calc N t / (6 * χ t) ≤ N t / χ t := by
          apply div_le_div_of_nonneg_left hN0.le hχ0
          linarith
      _ ≤ t ^ (a - ε) / t ^ (b + ε) :=
          div_le_div₀ (Real.rpow_nonneg ht'.le _) hNle (Real.rpow_pos_of_pos ht' _) hχge
  · intro ε hε
    filter_upwards [hNpos, hχpos, hN.2 (ε / 2) (half_pos hε), hχ.1 (ε / 2) (half_pos hε),
      self_mem_nhdsWithin, calculus_eventually_rpow_le ε (1 / 6) hε (by norm_num)]
      with t hN0 hχ0 hNge hχle ht hsmall
    have ht' : (0 : ℝ) < t := ht
    rw [Real.le_sqrt (Real.rpow_nonneg ht'.le _) (by positivity)]
    have hsq : (t ^ ((a - b) / 2 + ε)) ^ 2 = t ^ (a + ε / 2) / t ^ (b - ε / 2) * t ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht'.le, ← Real.rpow_sub ht',
        ← Real.rpow_add ht']
      congr 1
      push_cast
      ring
    rw [hsq]
    have hq : 0 ≤ t ^ (a + ε / 2) / t ^ (b - ε / 2) := by positivity
    calc t ^ (a + ε / 2) / t ^ (b - ε / 2) * t ^ ε
        ≤ t ^ (a + ε / 2) / t ^ (b - ε / 2) * (1 / 6) := mul_le_mul_of_nonneg_left hsmall hq
      _ = t ^ (a + ε / 2) / (6 * t ^ (b - ε / 2)) := by
          field_simp
      _ ≤ N t / (6 * χ t) :=
          div_le_div₀ hN0.le hNge (by positivity) (by linarith)

/-! ## Integration of the differential inequality `H' ≥ K H^{1+κ}` -/

theorem sec9_ode_integration_proof (H H' : ℝ → ℝ) (β τ K κ : ℝ) (hτ : 0 < τ) (hκ : 0 < κ)
    (hcont : ContinuousOn H (Icc β (β + τ)))
    (hderiv : ∀ x ∈ Ioo β (β + τ), HasDerivAt H (H' x) x)
    (hpos : ∀ x ∈ Icc β (β + τ), 0 < H x)
    (hlow : ∀ x ∈ Ioo β (β + τ), K * H x ^ (1 + κ) ≤ H' x) :
    κ * K * τ ≤ H β ^ (-κ) := by
  have hlt : β < β + τ := lt_add_of_pos_right β hτ
  have hGcont : ContinuousOn (fun x => H x ^ (-κ)) (Icc β (β + τ)) :=
    hcont.rpow_const (fun x hx => Or.inl (hpos x hx).ne')
  have hGderiv : ∀ x ∈ Ioo β (β + τ),
      HasDerivAt (fun y => H y ^ (-κ)) (H' x * (-κ) * H x ^ (-κ - 1)) x :=
    fun x hx => (hderiv x hx).rpow_const (Or.inl (hpos x (Ioo_subset_Icc_self hx)).ne')
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun y => H y ^ (-κ))
    (fun x => H' x * (-κ) * H x ^ (-κ - 1)) hlt hGcont hGderiv
  have hHc : 0 < H c := hpos c (Ioo_subset_Icc_self hc)
  have hprod : H c ^ (1 + κ) * H c ^ (-κ - 1) = 1 := by
    rw [← Real.rpow_add hHc, show 1 + κ + (-κ - 1) = (0 : ℝ) by ring, Real.rpow_zero]
  have hY : 0 < κ * H c ^ (-κ - 1) := mul_pos hκ (Real.rpow_pos_of_pos hHc _)
  have hmul := mul_le_mul_of_nonneg_right (hlow c hc) hY.le
  have hkey : κ * K = K * H c ^ (1 + κ) * (κ * H c ^ (-κ - 1)) := by
    calc κ * K = κ * K * (H c ^ (1 + κ) * H c ^ (-κ - 1)) := by rw [hprod, mul_one]
      _ = K * H c ^ (1 + κ) * (κ * H c ^ (-κ - 1)) := by ring
  have hbound : H' c * (-κ) * H c ^ (-κ - 1) ≤ -(κ * K) := by
    linarith
  have hslope : (H (β + τ) ^ (-κ) - H β ^ (-κ)) / τ ≤ -(κ * K) := by
    have h1 : β + τ - β = τ := by ring
    simp only [h1] at hceq
    rw [← hceq]
    exact hbound
  rw [div_le_iff₀ hτ] at hslope
  have hend : 0 < H (β + τ) ^ (-κ) :=
    Real.rpow_pos_of_pos (hpos (β + τ) (right_mem_Icc.mpr hlt.le)) _
  linarith

/-! ## The coarse polynomial bound -/

/-- `log(2 + x)^C ≤ M x^κ` for all `x ≥ 2`, for some `M > 0`. -/
lemma calculus_log_pow_le (C κ : ℝ) (hC : 0 ≤ C) (hκ : 0 < κ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 2 ≤ x → Real.log (2 + x) ^ C ≤ M * x ^ κ := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = κ / (2 * (C + 1)) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; positivity
  have h5 : 2 * (s * C) ≤ κ := by
    have h6 : 2 * (s * C) = κ * C / (C + 1) := by
      rw [hs]
      field_simp
    rw [h6, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨(s ^ C)⁻¹, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
  have h1 : Real.log (2 + x) ≤ (2 + x) ^ s / s := Real.log_le_rpow_div (by linarith) hspos
  have h2 : Real.log (2 + x) ^ C ≤ ((2 + x) ^ s / s) ^ C := Real.rpow_le_rpow hlog0 h1 hC
  have hdivpow : ((2 + x) ^ s / s) ^ C = (2 + x) ^ (s * C) / s ^ C := by
    rw [Real.div_rpow (by positivity) hspos.le, ← Real.rpow_mul (by linarith)]
  have h4 : (2 + x) ^ (s * C) ≤ x ^ κ := by
    calc (2 + x) ^ (s * C) ≤ (x ^ (2 : ℝ)) ^ (s * C) := by
          apply Real.rpow_le_rpow (by linarith) _ (by positivity)
          rw [Real.rpow_two]
          nlinarith
      _ = x ^ (2 * (s * C)) := by rw [← Real.rpow_mul hx0.le]
      _ ≤ x ^ κ := Real.rpow_le_rpow_of_exponent_le (by linarith) h5
  have hsC : 0 < s ^ C := Real.rpow_pos_of_pos hspos _
  calc Real.log (2 + x) ^ C ≤ (2 + x) ^ (s * C) / s ^ C := hdivpow ▸ h2
    _ ≤ x ^ κ / s ^ C := div_le_div_of_nonneg_right h4 hsC.le
    _ = (s ^ C)⁻¹ * x ^ κ := by ring

theorem sec9_coarse_bound_proof (χ χ' : ℝ → ℝ) (β₀ βc c a C : ℝ) (hβ : β₀ < βc) (hc : 0 < c)
    (ha : a < 1) (hC : 0 ≤ C) (hpos : ∀ x ∈ Ioo β₀ βc, 0 < χ x)
    (hderiv : ∀ x ∈ Ioo β₀ βc, HasDerivAt χ (χ' x) x)
    (hlow : ∀ x ∈ Ioo β₀ βc, c * χ x ^ (2 - a) / Real.log (2 + χ x) ^ C ≤ χ' x) :
    ∃ B C' : ℝ, 0 < C' ∧ ∀ᶠ β in 𝓝[<] βc, χ β ≤ B * (βc - β) ^ (-C') := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (1 - a) / 2 := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκdef]; linarith
  obtain ⟨M, hMpos, hlog⟩ := calculus_log_pow_le C κ hC hκpos
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = c / M := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hKdef]; exact div_pos hc hMpos
  -- where `χ ≥ 2`, the differential inequality becomes `χ' ≥ K χ^{1+κ}`
  have hlow' : ∀ x ∈ Ioo β₀ βc, 2 ≤ χ x → K * χ x ^ (1 + κ) ≤ χ' x := by
    intro x hx h2
    have hχx := hpos x hx
    have hL := hlog (χ x) h2
    have hLpos : 0 < Real.log (2 + χ x) ^ C :=
      Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
    refine le_trans ?_ (hlow x hx)
    rw [le_div_iff₀ hLpos]
    have e1 : χ x ^ (2 - a) = χ x ^ (1 + κ) * χ x ^ κ := by
      rw [← Real.rpow_add hχx]
      congr 1
      rw [hκdef]
      ring
    have hA : 0 ≤ K * χ x ^ (1 + κ) := by positivity
    calc K * χ x ^ (1 + κ) * Real.log (2 + χ x) ^ C
        ≤ K * χ x ^ (1 + κ) * (M * χ x ^ κ) := mul_le_mul_of_nonneg_left hL hA
      _ = c * χ x ^ (2 - a) := by
          rw [e1, hKdef]
          field_simp
  -- `χ` is strictly increasing
  have hcontχ : ContinuousOn χ (Ioo β₀ βc) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn χ (Ioo β₀ βc) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo β₀ βc) hcontχ
    intro x hx
    rw [interior_Ioo] at hx
    rw [(hderiv x hx).deriv]
    have hχx := hpos x hx
    refine lt_of_lt_of_le ?_ (hlow x hx)
    exact div_pos (mul_pos hc (Real.rpow_pos_of_pos hχx _))
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
  -- integrate up to `βc`
  have hkey : ∀ β ∈ Ioo β₀ βc, 2 ≤ χ β → κ * K * (βc - β) ≤ χ β ^ (-κ) := by
    intro β hβmem h2
    have hev : ∀ β' ∈ Ioo β βc, κ * K * (β' - β) ≤ χ β ^ (-κ) := by
      intro β' hβ'
      have hτ : 0 < β' - β := sub_pos.mpr hβ'.1
      have hend : β + (β' - β) = β' := by ring
      have hsub : Icc β (β + (β' - β)) ⊆ Ioo β₀ βc := by
        rw [hend]
        exact Icc_subset_Ioo hβmem.1 hβ'.2
      exact sec9_ode_integration_proof χ χ' β (β' - β) K κ hτ hκpos
        (fun x hx => (hderiv x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => hderiv x (hsub (Ioo_subset_Icc_self hx)))
        (fun x hx => hpos x (hsub hx))
        (fun x hx => hlow' x (hsub (Ioo_subset_Icc_self hx))
          (h2.trans (hmono.monotoneOn hβmem (hsub (Ioo_subset_Icc_self hx)) hx.1.le)))
    have hcontl : Continuous (fun β' : ℝ => κ * K * (β' - β)) := by fun_prop
    have ht : Tendsto (fun β' : ℝ => κ * K * (β' - β)) (𝓝[<] βc) (𝓝 (κ * K * (βc - β))) :=
      (hcontl.tendsto βc).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsLT hβmem.2) hev)
  have hbound : ∀ β ∈ Ioo β₀ βc, 2 ≤ χ β →
      χ β ≤ (κ * K) ^ (-(1 / κ)) * (βc - β) ^ (-(1 / κ)) := by
    intro β hβmem h2
    have h := hkey β hβmem h2
    have hχβ := hpos β hβmem
    have hd : 0 < βc - β := sub_pos.mpr hβmem.2
    have hpos' : 0 < κ * K * (βc - β) := by positivity
    have h' := Real.rpow_le_rpow_of_nonpos (z := -(1 / κ)) hpos' h
      (neg_nonpos.mpr (one_div_pos.mpr hκpos).le)
    rw [← Real.rpow_mul hχβ.le, neg_mul_neg, mul_one_div_cancel hκpos.ne', Real.rpow_one] at h'
    rwa [Real.mul_rpow (by positivity) hd.le] at h'
  refine ⟨max 2 ((κ * K) ^ (-(1 / κ))), 1 / κ, by positivity, ?_⟩
  have hlo : max β₀ (βc - 1) < βc := max_lt hβ (by linarith)
  filter_upwards [Ioo_mem_nhdsLT hlo] with β hβ'
  have hβmem : β ∈ Ioo β₀ βc := ⟨(le_max_left _ _).trans_lt hβ'.1, hβ'.2⟩
  have hd : 0 < βc - β := sub_pos.mpr hβ'.2
  have hd1 : βc - β ≤ 1 := by
    have := (le_max_right β₀ (βc - 1)).trans_lt hβ'.1
    linarith
  have hone : 1 ≤ (βc - β) ^ (-(1 / κ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.mpr (by positivity))
  have hBnn : 0 ≤ max 2 ((κ * K) ^ (-(1 / κ))) := le_trans (by norm_num) (le_max_left _ _)
  by_cases h2 : 2 ≤ χ β
  · calc χ β ≤ (κ * K) ^ (-(1 / κ)) * (βc - β) ^ (-(1 / κ)) := hbound β hβmem h2
      _ ≤ max 2 ((κ * K) ^ (-(1 / κ))) * (βc - β) ^ (-(1 / κ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · push Not at h2
    calc χ β ≤ 2 := h2.le
      _ ≤ max 2 ((κ * K) ^ (-(1 / κ))) := le_max_left _ _
      _ = max 2 ((κ * K) ^ (-(1 / κ))) * 1 := (mul_one _).symm
      _ ≤ max 2 ((κ * K) ^ (-(1 / κ))) * (βc - β) ^ (-(1 / κ)) :=
          mul_le_mul_of_nonneg_left hone hBnn

/-! ## Increments of a function with nonnegative nondecreasing derivative -/

theorem sec10_3_pressure_increment_proof (P m : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (hcont : ContinuousOn P (Icc 0 h)) (hderiv : ∀ x ∈ Ioo 0 h, HasDerivAt P (m x) x)
    (hm0 : ∀ x ∈ Icc 0 h, 0 ≤ m x) (hmono : MonotoneOn m (Icc 0 h)) :
    h / 2 * m (h / 2) ≤ P h - P 0 ∧ P h - P 0 ≤ h * m h := by
  have hh2 : 0 < h / 2 := half_pos hh
  have hh2h : h / 2 < h := half_lt_self hh
  have hmid : h / 2 ∈ Icc 0 h := ⟨hh2.le, hh2h.le⟩
  have hhmem : h ∈ Icc 0 h := ⟨hh.le, le_rfl⟩
  constructor
  · obtain ⟨c1, hc1, hc1eq⟩ := exists_hasDerivAt_eq_slope P m hh2
      (hcont.mono (Icc_subset_Icc le_rfl hh2h.le))
      (fun x hx => hderiv x ⟨hx.1, hx.2.trans hh2h⟩)
    obtain ⟨c2, hc2, hc2eq⟩ := exists_hasDerivAt_eq_slope P m hh2h
      (hcont.mono (Icc_subset_Icc hh2.le le_rfl))
      (fun x hx => hderiv x ⟨hh2.trans hx.1, hx.2⟩)
    have hmc1 : 0 ≤ m c1 := hm0 c1 ⟨hc1.1.le, (hc1.2.trans hh2h).le⟩
    have hmc2 : m (h / 2) ≤ m c2 := hmono hmid ⟨(hh2.trans hc2.1).le, hc2.2.le⟩ hc2.1.le
    rw [hc1eq, sub_zero, le_div_iff₀ hh2] at hmc1
    rw [hc2eq, le_div_iff₀ (sub_pos.mpr hh2h)] at hmc2
    nlinarith
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope P m hh hcont hderiv
    have hmc : m c ≤ m h := hmono ⟨hc.1.le, hc.2.le⟩ hhmem hc.2.le
    rw [hceq, sub_zero, div_le_iff₀ hh] at hmc
    linarith

/-! ## Power laws along a path: the increment `P(h) - P(0)` -/

theorem thm_1_1_pressure_path_proof (q w : ℝ) (hf : ℝ → ℝ) (m P : ℝ → ℝ → ℝ)
    (hcont : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn (P t) (Icc 0 (hf t)))
    (hderiv : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioo 0 (hf t), HasDerivAt (P t) (m t x) x)
    (hm0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc 0 (hf t), 0 ≤ m t x)
    (hmono : ∀ᶠ t in 𝓝[>] (0 : ℝ), MonotoneOn (m t) (Icc 0 (hf t)))
    (hh : PowerLaw hf q) (hm : PowerLaw (fun t => m t (hf t)) w)
    (hm2 : PowerLaw (fun t => m t (hf t / 2)) w) :
    PowerLaw (fun t => P t (hf t) - P t 0) (q + w) := by
  have hpos := calculus_eventually_pos_of_GE hh.2
  have hinc : ∀ᶠ t in 𝓝[>] (0 : ℝ), hf t / 2 * m t (hf t / 2) ≤ P t (hf t) - P t 0 ∧
      P t (hf t) - P t 0 ≤ hf t * m t (hf t) := by
    filter_upwards [hpos, hcont, hderiv, hm0, hmono] with t h1 h2 hm0t h4 h5
    exact sec10_3_pressure_increment_proof (P t) (m t) (hf t) h1 h2 hm0t h4 h5
  have hmnn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ m t (hf t) := by
    filter_upwards [hpos, hm0] with t h1 hm0t
    exact hm0t _ ⟨h1.le, le_rfl⟩
  constructor
  · intro ε hε
    filter_upwards [hinc, hpos, hmnn, hh.1 (ε / 2) (half_pos hε), hm.1 (ε / 2) (half_pos hε),
      self_mem_nhdsWithin] with t hi h1 hmn hle1 hle2 ht
    have ht' : (0 : ℝ) < t := ht
    calc P t (hf t) - P t 0 ≤ hf t * m t (hf t) := hi.2
      _ ≤ t ^ (q - ε / 2) * t ^ (w - ε / 2) :=
          mul_le_mul hle1 hle2 hmn (Real.rpow_nonneg ht'.le _)
      _ = t ^ (q + w - ε) := by
          rw [← Real.rpow_add ht']
          congr 1
          ring
  · intro ε hε
    filter_upwards [hinc, hpos, hh.2 (ε / 3) (by positivity), hm2.2 (ε / 3) (by positivity),
      self_mem_nhdsWithin, calculus_eventually_rpow_le (ε / 3) (1 / 2) (by positivity)
        (by norm_num)] with t hi h1 hge1 hge2 ht hsmall
    have ht' : (0 : ℝ) < t := ht
    have hA : 0 ≤ t ^ (q + ε / 3) * t ^ (w + ε / 3) := by positivity
    calc t ^ (q + w + ε) = t ^ (q + ε / 3) * t ^ (w + ε / 3) * t ^ (ε / 3) := by
          rw [← Real.rpow_add ht', ← Real.rpow_add ht']
          congr 1
          ring
      _ ≤ t ^ (q + ε / 3) * t ^ (w + ε / 3) * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hA
      _ = t ^ (q + ε / 3) / 2 * t ^ (w + ε / 3) := by ring
      _ ≤ hf t / 2 * m t (hf t / 2) :=
          mul_le_mul (by linarith) hge2 (Real.rpow_nonneg ht'.le _) (by linarith)
      _ ≤ P t (hf t) - P t 0 := hi.1

/-! ## Square root of a ratio of power laws -/

theorem thm_1_1_second_moment_length_proof (Δ E : ℝ) (N χ : ℝ → ℝ) (hN : PowerLaw N (-((5 - pExp Δ) * nuExp E)))
    (hχ : PowerLaw χ (-gammaExp Δ E)) :
    PowerLaw (fun t => Real.sqrt (N t / (6 * χ t))) (-nuExp E) := by
  have h := calculus_sqrt_ratio_powerLaw N χ _ _ hN hχ
  have he : (-((5 - pExp Δ) * nuExp E) - -gammaExp Δ E) / 2 = -nuExp E := by
    unfold gammaExp
    ring
  rwa [he] at h

end IsingThermal
