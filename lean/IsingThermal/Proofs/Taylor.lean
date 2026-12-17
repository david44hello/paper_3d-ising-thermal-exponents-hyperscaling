-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Low Taylor coefficients of `½ log(1 + sinh² h / x)`

Fix `x > 0` and write `s = sinh h`, `c = cosh h`, `P = x + s²` (so `P > 0`). Using
`c² = 1 + s²`, the first three derivatives of `g(h) = ½ log(1 + s² / x)` are

* `g' = s c / P`,
* `g'' = (x + (2x - 1) s²) / P²`,
* `g''' = 2 s c (2x² - 3x - (2x - 1) s²) / P³`,

and differentiating once more at `h = 0` (where `s = 0`, `c = 1`, `P = x`) gives
`g''''(0) = 2 (2x² - 3x) / x³ = 4/x - 6/x²`, while `g''(0) = x / x² = 1/x`.
-/

@[expose] public section

namespace IsingThermal

/-- The denominator `x + sinh² h` is positive for `x > 0`. -/
lemma taylorLow_den_pos {x : ℝ} (hx : 0 < x) (h : ℝ) : 0 < x + Real.sinh h ^ 2 := by
  positivity

/-- Derivative of the denominator `x + sinh² h`. -/
lemma taylorLow_hasDerivAt_den (x h : ℝ) :
    HasDerivAt (fun t => x + Real.sinh t ^ 2) (2 * Real.sinh h * Real.cosh h) h := by
  have := ((Real.hasDerivAt_sinh h).pow 2).const_add x
  convert this using 1
  simp

/-- First derivative: `g' = s c / P`. -/
lemma taylorLow_deriv0 {x : ℝ} (hx : 0 < x) :
    deriv (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) =
      fun h => Real.sinh h * Real.cosh h / (x + Real.sinh h ^ 2) := by
  funext h
  have hpos : 0 < 1 + Real.sinh h ^ 2 / x := by positivity
  have hd := (((((Real.hasDerivAt_sinh h).pow 2).div_const x).const_add 1).log
    hpos.ne').div_const 2
  refine hd.deriv.trans ?_
  have hP := taylorLow_den_pos hx h
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Second derivative: `g'' = (x + (2x - 1) s²) / P²`. -/
lemma taylorLow_deriv1 {x : ℝ} (hx : 0 < x) :
    deriv (fun h => Real.sinh h * Real.cosh h / (x + Real.sinh h ^ 2)) =
      fun h => (x + (2 * x - 1) * Real.sinh h ^ 2) / (x + Real.sinh h ^ 2) ^ 2 := by
  funext h
  have hP := taylorLow_den_pos hx h
  have hd := ((Real.hasDerivAt_sinh h).mul (Real.hasDerivAt_cosh h)).div
    (taylorLow_hasDerivAt_den x h) hP.ne'
  refine hd.deriv.trans ?_
  simp only [Pi.mul_apply]
  congr 1
  linear_combination (x - Real.sinh h ^ 2) * Real.cosh_sq h

/-- Third derivative: `g''' = 2 s c (2x² - 3x - (2x - 1) s²) / P³`. -/
lemma taylorLow_deriv2 {x : ℝ} (hx : 0 < x) :
    deriv (fun h => (x + (2 * x - 1) * Real.sinh h ^ 2) / (x + Real.sinh h ^ 2) ^ 2) =
      fun h => 2 * Real.sinh h * Real.cosh h *
        (2 * x ^ 2 - 3 * x - (2 * x - 1) * Real.sinh h ^ 2) / (x + Real.sinh h ^ 2) ^ 3 := by
  funext h
  have hP := taylorLow_den_pos hx h
  have hN : HasDerivAt (fun t => x + (2 * x - 1) * Real.sinh t ^ 2)
      ((2 * x - 1) * (2 * Real.sinh h * Real.cosh h)) h := by
    have := (((Real.hasDerivAt_sinh h).pow 2).const_mul (2 * x - 1)).const_add x
    convert this using 1
    simp
  have hd := hN.div ((taylorLow_hasDerivAt_den x h).pow 2) (pow_ne_zero 2 hP.ne')
  refine hd.deriv.trans ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Fourth derivative at the origin: `g''''(0) = 4/x - 6/x²`. -/
lemma taylorLow_deriv3_zero {x : ℝ} (hx : 0 < x) :
    deriv (fun h => 2 * Real.sinh h * Real.cosh h *
        (2 * x ^ 2 - 3 * x - (2 * x - 1) * Real.sinh h ^ 2) / (x + Real.sinh h ^ 2) ^ 3) 0 =
      4 / x - 6 / x ^ 2 := by
  have hP := taylorLow_den_pos hx 0
  have hM := (((Real.hasDerivAt_sinh 0).pow 2).const_mul (2 * x - 1)).const_sub
    (2 * x ^ 2 - 3 * x)
  have hd := ((((Real.hasDerivAt_sinh 0).const_mul 2).mul (Real.hasDerivAt_cosh 0)).mul hM).div
    ((taylorLow_hasDerivAt_den x 0).pow 3) (pow_ne_zero 3 hP.ne')
  refine hd.deriv.trans ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Real.sinh_zero, Real.cosh_zero]
  field_simp
  ring

theorem sec10_2_taylor_low_proof (x : ℝ) (hx : 0 < x) :
    iteratedDeriv 2 (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) 0 = 1 / x ∧
      iteratedDeriv 4 (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) 0 = 4 / x - 6 / x ^ 2 := by
  have h2 : iteratedDeriv 2 (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) =
      fun h => (x + (2 * x - 1) * Real.sinh h ^ 2) / (x + Real.sinh h ^ 2) ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, taylorLow_deriv0 hx, taylorLow_deriv1 hx]
  refine ⟨?_, ?_⟩
  · rw [h2]
    simp only [Real.sinh_zero]
    field_simp
    ring
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, h2, taylorLow_deriv2 hx,
      taylorLow_deriv3_zero hx]

end IsingThermal
