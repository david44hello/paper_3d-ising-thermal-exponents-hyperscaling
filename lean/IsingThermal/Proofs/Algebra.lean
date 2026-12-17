-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingThermal.Defs.Exponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponent algebra and power-law bookkeeping

Elementary identities and inequalities between the exponents `p = 2Δ`, `y_h = 3 - Δ`,
`ν = 1/(3 - E)`, `γ = (3 - p) ν` and `w(q) = max {q - γ, q Δ / y_h}`, under the standing
assumptions `1 < p < E < 3`, together with real-power manipulations: merging powers of a
positive base, a chain of lower bounds for a product response, and the failure of a
power-law upper bound once the exponent gap is positive.
-/

@[expose] public section

open Real

namespace IsingThermal

/-- Under `1 < 2Δ < E < 3`: `3 - E > 0` and `y_h = 3 - Δ > 0`. -/
theorem algebra_pos_aux (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E) (hE : E < 3) :
    0 < 3 - E ∧ 0 < yh Δ ∧ 0 < 3 - 2 * Δ := by
  unfold pExp at hp hpE
  unfold yh
  refine ⟨by linarith, by linarith, by linarith⟩

theorem thm_1_1_gamma_gt_one_proof (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E)
    (hE : E < 3) :
    0 < nuExp E ∧ 1 < gammaExp Δ E := by
  obtain ⟨h3E, -, -⟩ := algebra_pos_aux Δ E hp hpE hE
  unfold pExp at hpE
  refine ⟨by unfold nuExp; positivity, ?_⟩
  unfold gammaExp nuExp pExp
  rw [mul_one_div, one_lt_div h3E]
  linarith

theorem thm_1_1_hyperscaling_identity_proof (Δ E : ℝ) (j : ℕ) :
    respExp Δ E j = j * gammaExp Δ E + 3 * ((j : ℝ) - 1) * nuExp E := by
  unfold respExp gammaExp pExp yh
  ring

theorem thm_1_1_crossover_proof (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E) (hE : E < 3)
    (q : ℝ) :
    (q ≤ nuExp E * yh Δ → wExp Δ E q = q * Δ / yh Δ) ∧
      (nuExp E * yh Δ ≤ q → wExp Δ E q = q - gammaExp Δ E) := by
  obtain ⟨-, hy, h32⟩ := algebra_pos_aux Δ E hp hpE hE
  have hdiff : (q - gammaExp Δ E) - q * Δ / yh Δ =
      (3 - 2 * Δ) * (q / yh Δ - nuExp E) := by
    unfold gammaExp pExp
    have hy' : yh Δ ≠ 0 := hy.ne'
    field_simp
    unfold yh
    ring
  constructor
  · intro hq
    have hqy : q / yh Δ ≤ nuExp E := by rw [div_le_iff₀ hy]; exact hq
    have hprod : (3 - 2 * Δ) * (q / yh Δ - nuExp E) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h32.le (by linarith)
    unfold wExp
    exact max_eq_right (by linarith)
  · intro hq
    have hqy : nuExp E ≤ q / yh Δ := by rw [le_div_iff₀ hy]; exact hq
    have hprod : 0 ≤ (3 - 2 * Δ) * (q / yh Δ - nuExp E) :=
      mul_nonneg h32.le (by linarith)
    unfold wExp
    exact max_eq_left (by linarith)

theorem sec9_a0_lt_half_proof (p : ℝ) (hp1 : 1 < p) (hp3 : p < 3) :
    (3 - 2 * p) / (3 - p) < 1 / 2 := by
  have h : 0 < 3 - p := by linarith
  rw [div_lt_iff₀ h]
  linarith

theorem sec10_3_path_exponent_proof (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E)
    (hE : E < 3) (q : ℝ) :
    1 - (3 - 2 * Δ) / yh Δ = Δ / yh Δ ∧
      q - min (nuExp E) (q / yh Δ) * (3 - pExp Δ) = wExp Δ E q := by
  obtain ⟨-, hy, -⟩ := algebra_pos_aux Δ E hp hpE hE
  have hy' : yh Δ ≠ 0 := hy.ne'
  have hfirst : 1 - (3 - 2 * Δ) / yh Δ = Δ / yh Δ := by
    field_simp
    unfold yh
    ring
  refine ⟨hfirst, ?_⟩
  obtain ⟨hlow, hhigh⟩ := thm_1_1_crossover_proof Δ E hp hpE hE q
  rcases le_total (nuExp E) (q / yh Δ) with h | h
  · rw [min_eq_left h, hhigh ((le_div_iff₀ hy).mp h)]
    unfold gammaExp
    ring
  · rw [min_eq_right h, hlow ((div_le_iff₀ hy).mp h)]
    have : q / yh Δ * (3 - pExp Δ) = q * ((3 - 2 * Δ) / yh Δ) := by
      unfold pExp
      ring
    rw [this, mul_div_assoc]
    have hfactor : q - q * ((3 - 2 * Δ) / yh Δ) = q * (1 - (3 - 2 * Δ) / yh Δ) := by ring
    rw [hfactor, hfirst]

theorem eq_9_3_full_response_proof (I O A χ k H r c cI cO p E η b₀ a₀ : ℝ) (hr : 0 < r)
    (hA : 0 < A) (hχ : 0 < χ) (hH : 0 < H) (hc : 0 ≤ c) (hcI : 0 ≤ cI) (hcO : 0 ≤ cO)
    (hI : cI * A * r ^ (-E - η) ≤ I)
    (hO : cO * χ ^ 2 * r ^ (-3 * η * b₀ - η) * H ^ (-a₀ - η) ≤ O)
    (hk : c * I * O / A ^ 2 ≤ χ ^ 2 * k) (hAr : A ≤ r ^ (-p + η)) :
    c * cI * cO * r ^ (p - E - (3 + 3 * b₀) * η) * H ^ (-a₀ - η) ≤ k := by
  set u := r ^ (-E - η) with hu
  set v := r ^ (-3 * η * b₀ - η) with hv
  set w := r ^ (p - η) with hw
  set h := H ^ (-a₀ - η) with hh
  have hu0 : 0 < u := rpow_pos_of_pos hr _
  have hv0 : 0 < v := rpow_pos_of_pos hr _
  have hw0 : 0 < w := rpow_pos_of_pos hr _
  have hh0 : 0 < h := rpow_pos_of_pos hH _
  have hmerge : r ^ (p - E - (3 + 3 * b₀) * η) = u * v * w := by
    rw [hu, hv, hw, ← rpow_add hr, ← rpow_add hr]
    ring_nf
  have hwA : w * A ≤ 1 := by
    calc w * A ≤ w * r ^ (-p + η) := by gcongr
      _ = 1 := by rw [hw, ← rpow_add hr]; ring_nf; exact rpow_zero r
  have hIlow : 0 ≤ cI * A * u := by positivity
  have hOlow : 0 ≤ cO * χ ^ 2 * v * h := by positivity
  have hbase : 0 ≤ c * (cI * A * u) * (cO * χ ^ 2 * v * h) / A ^ 2 := by positivity
  have hkey : χ ^ 2 * (c * cI * cO * (u * v * w) * h) ≤ χ ^ 2 * k := by
    calc χ ^ 2 * (c * cI * cO * (u * v * w) * h)
        = (c * (cI * A * u) * (cO * χ ^ 2 * v * h) / A ^ 2) * (w * A) := by
          field_simp
      _ ≤ (c * (cI * A * u) * (cO * χ ^ 2 * v * h) / A ^ 2) * 1 := by gcongr
      _ = c * (cI * A * u) * (cO * χ ^ 2 * v * h) / A ^ 2 := mul_one _
      _ ≤ c * I * O / A ^ 2 := by
          gcongr
          exact mul_nonneg hc (hIlow.trans hI)
      _ ≤ χ ^ 2 * k := hk
  rw [hmerge]
  have hχ2 : 0 < χ ^ 2 := by positivity
  have := le_of_mul_le_mul_left hkey hχ2
  linarith

theorem sec9_2_scale_exponent_proof (ν α r : ℝ) (hα : 0 < α) (hαν : α < ν) (hr : 0 < r) :
    r ^ (-1 / (ν - α)) * r ^ (1 / ν) = r ^ (-α / (ν * (ν - α))) := by
  rw [← rpow_add hr]
  congr 1
  have hν : ν ≠ 0 := (hα.trans hαν).ne'
  have hνα : ν - α ≠ 0 := (sub_pos.mpr hαν).ne'
  field_simp
  ring

theorem sec9_2_contradiction_proof (ν α lam c κ C : ℝ) (hα : 0 < α) (hαν : α < ν) (hκ : 0 < κ)
    (hC : 0 < C) (hloss : α / (ν * (ν - α)) + lam < c * κ) :
    ∃ r₀ : ℝ, ∀ r H : ℝ, r₀ ≤ r → r ^ c ≤ H →
      ¬ (r ^ (-1 / (ν - α)) * r ^ (1 / ν - lam) ≤ C * H ^ (-κ)) := by
  set δ := c * κ - α / (ν * (ν - α)) - lam with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  refine ⟨(C + 1) ^ (1 / δ), ?_⟩
  intro r H hr0 hrH hbound
  have hC1 : 0 < C + 1 := by linarith
  have hr0pos : 0 < (C + 1) ^ (1 / δ) := rpow_pos_of_pos hC1 _
  have hr : 0 < r := hr0pos.trans_le hr0
  -- `r^δ ≥ C + 1`
  have hbig : C + 1 ≤ r ^ δ := by
    calc C + 1 = ((C + 1) ^ (1 / δ)) ^ δ := by
          rw [← rpow_mul hC1.le, one_div_mul_cancel hδpos.ne', rpow_one]
      _ ≤ r ^ δ := rpow_le_rpow hr0pos.le hr0 hδpos.le
  -- `H^(-κ) ≤ r^(-cκ)`
  have hrc : 0 < r ^ c := rpow_pos_of_pos hr _
  have hH : H ^ (-κ) ≤ r ^ (c * -κ) := by
    rw [rpow_mul hr.le]
    exact rpow_le_rpow_of_nonpos hrc hrH (by linarith)
  -- merge the left side into a single power
  have hν : ν ≠ 0 := (hα.trans hαν).ne'
  have hνα : ν - α ≠ 0 := (sub_pos.mpr hαν).ne'
  have hexp : -1 / (ν - α) + (1 / ν - lam) = -α / (ν * (ν - α)) - lam := by
    field_simp
    ring
  rw [← rpow_add hr, hexp] at hbound
  have hstep : r ^ (-α / (ν * (ν - α)) - lam) ≤ C * r ^ (c * -κ) :=
    hbound.trans (mul_le_mul_of_nonneg_left hH hC.le)
  have hsplit : r ^ δ = r ^ (-α / (ν * (ν - α)) - lam) * r ^ (-(c * -κ)) := by
    rw [← rpow_add hr, hδ]
    congr 1
    ring
  have hinv : r ^ (c * -κ) * r ^ (-(c * -κ)) = 1 := by
    rw [← rpow_add hr, add_neg_cancel, rpow_zero]
  have hpos : 0 < r ^ (-(c * -κ)) := rpow_pos_of_pos hr _
  have hfinal : r ^ δ ≤ C := by
    rw [hsplit]
    calc r ^ (-α / (ν * (ν - α)) - lam) * r ^ (-(c * -κ))
        ≤ C * r ^ (c * -κ) * r ^ (-(c * -κ)) := mul_le_mul_of_nonneg_right hstep hpos.le
      _ = C := by rw [mul_assoc, hinv, mul_one]
  linarith

end IsingThermal
