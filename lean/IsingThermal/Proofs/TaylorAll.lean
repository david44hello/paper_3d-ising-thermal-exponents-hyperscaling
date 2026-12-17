-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingThermal.Proofs.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# All even coefficients of a Lee–Yang pressure factor

Expand the first derivative by an exact finite geometric identity. The remainder
contains a factor `sinh(h)^(2j)`, so its derivative of order `2j - 1` vanishes
at zero. No infinite series or interchange of limits is needed.
-/

@[expose] public section

namespace IsingThermal

namespace PressureTaylor

/-- Up to order `m`, only the derivative of order `m` can survive at zero.
In that derivative each of the `m` hyperbolic sines is differentiated once. -/
lemma sinhJet (F : ℝ → ℝ) (hF : ∀ n : ℕ, ContDiffAt ℝ n F 0)
    (m n : ℕ) (hn : n ≤ m) :
    iteratedDeriv n (fun h => Real.sinh h ^ m * F h) 0 =
      if n = m then (m.factorial : ℝ) * F 0 else 0 := by
  induction m generalizing n with
  | zero =>
      obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
      simp
  | succ m ih =>
      cases n with
      | zero => simp
      | succ n =>
          have hprod : (fun h => Real.sinh h ^ (m+1) * F h) =
              fun h => Real.sinh h * (Real.sinh h ^ m * F h) := by
            funext h
            rw [pow_succ', mul_assoc]
          have hs : ContDiffAt ℝ (↑(n+1 : ℕ)) Real.sinh 0 := Real.contDiff_sinh.contDiffAt
          rw [hprod, iteratedDeriv_fun_mul hs ((hs.pow m).mul (hF (n+1))),
            Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
          · rw [Nat.choose_one_right, iteratedDeriv_one, (Real.hasDerivAt_sinh 0).deriv,
              Real.cosh_zero, mul_one, Nat.add_sub_cancel, ih n (by omega)]
            by_cases h : n = m
            · subst n
              simp [Nat.factorial_succ, mul_assoc]
            · simp [h]
          · intro i hi' hi
            have himem := Finset.mem_range.mp hi'
            by_cases hz : i = 0
            · simp [hz]
            · have hlt : n + 1 - i < m := by omega
              simp [ih _ hlt.le, hlt.ne]

/-- The first derivative, split into its first `j` terms and its exact remainder. -/
lemma finiteExpansion (j : ℕ) {x : ℝ} (hx : 0 < x) (s c : ℝ) :
    s * c / (x + s ^ 2) =
      (∑ k ∈ Finset.Icc 1 j, (s ^ (2*k-1) * c) * ((-1 : ℝ) ^ (k-1) * x⁻¹ ^ k)) +
      s ^ (2*j) * ((s * c / (x + s ^ 2)) * ((-1 : ℝ) ^ j * x⁻¹ ^ j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
      conv_lhs => rw [ih]
      rw [Finset.sum_Icc_succ_top (by omega), add_assoc]
      congr 1
      have hden : 0 < x + s ^ 2 := by positivity
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Nat.add_sub_cancel,
        show 2 * (j + 1) = 2 * j + 2 by omega, pow_add s _ 2, pow_succ s,
        pow_succ x⁻¹, pow_succ (-1 : ℝ)]
      field_simp
      ring

end PressureTaylor

open PressureTaylor

theorem sec10_2_taylor_coefficients_proof (j : ℕ) (hj : 1 ≤ j) :
    ∃ c : ℕ → ℝ, c j = (-1) ^ (j - 1) * ((2 * j).factorial : ℝ) / (2 * j) ∧
      ∀ x : ℝ, 0 < x →
        iteratedDeriv (2 * j) (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) 0 =
          ∑ k ∈ Finset.Icc 1 j, c k * x⁻¹ ^ k := by
  let n := 2*j - 1
  have hn : n + 1 = 2*j := by unfold n; omega
  let basis (k : ℕ) := fun h => Real.sinh h ^ (2*k-1) * Real.cosh h
  refine ⟨fun k => iteratedDeriv n (basis k) 0 * (-1 : ℝ) ^ (k-1), ?_, ?_⟩
  · have hjet : iteratedDeriv n (basis j) 0 = (n.factorial : ℝ) := by
      simpa [basis, n] using
        sinhJet Real.cosh (fun _ => Real.contDiff_cosh.contDiffAt) n n le_rfl
    have hfac : ((2*j).factorial : ℝ) = 2*j*(n.factorial : ℝ) := by
      rw [← hn, Nat.factorial_succ, Nat.cast_mul, hn]
      push_cast
      ring
    simp only [hjet, hfac]
    have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    field_simp
  · intro x hx
    let term (k : ℕ) := fun h => basis k h * ((-1 : ℝ) ^ (k-1) * x⁻¹ ^ k)
    let tail := fun h => (Real.sinh h * Real.cosh h / (x + Real.sinh h ^ 2)) *
      ((-1 : ℝ) ^ j * x⁻¹ ^ j)
    have ht : ∀ k ∈ Finset.Icc 1 j, ContDiffAt ℝ n (term k) 0 := by
      intro k _
      unfold term basis
      fun_prop
    have htail : ∀ d : ℕ, ContDiffAt ℝ d tail 0 := by
      intro d
      unfold tail
      fun_prop (disch := simp [hx.ne'])
    have hsplit :
        (fun h => Real.sinh h * Real.cosh h / (x + Real.sinh h ^ 2)) =
        fun h => (∑ k ∈ Finset.Icc 1 j, term k h) + Real.sinh h ^ (2*j) * tail h :=
      funext fun h => finiteExpansion j hx _ _
    have hz : iteratedDeriv n (fun h => Real.sinh h ^ (2*j) * tail h) 0 = 0 := by
      rw [sinhJet tail htail _ _ (by omega)]
      simp [show n ≠ 2*j by omega]
    conv_lhs => rw [← hn, iteratedDeriv_succ', taylorLow_deriv0 hx, hsplit]
    rw [iteratedDeriv_fun_add (ContDiffAt.sum ht)
        ((Real.contDiff_sinh.contDiffAt.pow (2*j)).mul (htail n)),
      hz, add_zero, iteratedDeriv_fun_sum ht]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold term
    rw [iteratedDeriv_mul_const_field, mul_assoc]

end IsingThermal
