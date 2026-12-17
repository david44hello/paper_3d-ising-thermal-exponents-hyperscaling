-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Finite inequalities

Elementary real inequalities used by the deductive steps:

* the square root of `1 - K/κ₀` for a positive semidefinite kernel `K` with constant diagonal `κ₀`
  satisfies the triangle inequality;
* a Markov-type counting step: two nonnegative functions with small averages are both small at a
  common index;
* a telescoping bound on the total variation of a sequence with controlled upward increments;
* log-convexity of finite negative moments, its passage to limits, and the geometric lower bound
  it implies.
-/

@[expose] public section

open Filter Topology

namespace IsingThermal

/-! ## The square-root triangle inequality for a positive semidefinite kernel -/

/-- If the quadratic form `s² a + t² b + s t (c - a - b)` is nonnegative for all real `s, t`, then
`√c ≤ √a + √b`. -/
theorem finite_sqrt_triangle_of_form {a b c : ℝ}
    (hP : ∀ s t : ℝ, 0 ≤ s ^ 2 * a + t ^ 2 * b + s * t * (c - a - b)) :
    Real.sqrt c ≤ Real.sqrt a + Real.sqrt b := by
  have ha : 0 ≤ a := by simpa using hP 1 0
  have hb : 0 ≤ b := by simpa using hP 0 1
  have hdisc : discrim a (c - a - b) b ≤ 0 := by
    refine discrim_le_zero fun x => ?_
    have h := hP x 1
    linear_combination h
  rw [discrim] at hdisc
  have hA : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hB : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hA0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hB0 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hAB : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg hA0 hB0
  have hm : c - a - b ≤ 2 * (Real.sqrt a * Real.sqrt b) := by
    have hsq : (c - a - b) ^ 2 ≤ (2 * (Real.sqrt a * Real.sqrt b)) ^ 2 := by
      have : (2 * (Real.sqrt a * Real.sqrt b)) ^ 2 = 4 * a * b := by
        rw [mul_pow, mul_pow, hA, hB]; ring
      rw [this]; linarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [hA, hB]

/-- The quadratic form of a positive semidefinite kernel at three distinct points, with weights
`s`, `t - s` and `-t`. -/
theorem finite_kernel_three_point {ι : Type*} (K : ι → ι → ℝ) (κ₀ : ℝ)
    (hsymm : ∀ i j, K i j = K j i)
    (hpsd : ∀ (s : Finset ι) (w : ι → ℝ), 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j)
    (hdiag : ∀ i, K i i = κ₀) {i j l : ι} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (s t : ℝ) :
    0 ≤ s ^ 2 * κ₀ + (t - s) ^ 2 * κ₀ + t ^ 2 * κ₀ + 2 * (s * (t - s)) * K i j
      - 2 * (s * t) * K i l - 2 * ((t - s) * t) * K j l := by
  classical
  have h := hpsd {i, j, l} (fun x => if x = i then s else if x = j then t - s else -t)
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hij, hil, hjl,
    Finset.sum_singleton, ite_true, ite_false, or_self, not_false_eq_true, hij.symm, hjl.symm,
    hil.symm] at h
  rw [hsymm j i, hsymm l i, hsymm l j, hdiag i, hdiag j, hdiag l] at h
  linear_combination h

theorem sec1_2_sqrt_k_triangle_proof {ι : Type*} (K : ι → ι → ℝ) (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hsymm : ∀ i j, K i j = K j i)
    (hpsd : ∀ (s : Finset ι) (w : ι → ℝ), 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j)
    (hdiag : ∀ i, K i i = κ₀) (i j l : ι) :
    Real.sqrt (1 - K i l / κ₀) ≤ Real.sqrt (1 - K i j / κ₀) + Real.sqrt (1 - K j l / κ₀) := by
  by_cases hij : i = j
  · subst hij; simp [hdiag, hκ₀.ne']
  by_cases hjl : j = l
  · subst hjl; simp [hdiag, hκ₀.ne']
  by_cases hil : i = l
  · subst hil; simp only [hdiag, div_self hκ₀.ne', sub_self, Real.sqrt_zero]; positivity
  refine finite_sqrt_triangle_of_form fun s t => ?_
  have h := finite_kernel_three_point K κ₀ hsymm hpsd hdiag hij hjl hil s t
  have hform : s ^ 2 * κ₀ + (t - s) ^ 2 * κ₀ + t ^ 2 * κ₀ + 2 * (s * (t - s)) * K i j
      - 2 * (s * t) * K i l - 2 * ((t - s) * t) * K j l =
      (2 * κ₀) * (s ^ 2 * (1 - K i j / κ₀) + t ^ 2 * (1 - K j l / κ₀) +
        s * t * ((1 - K i l / κ₀) - (1 - K i j / κ₀) - (1 - K j l / κ₀))) := by
    field_simp
    ring
  rw [hform] at h
  exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : (0 : ℝ) < 2 * κ₀)

/-! ## A common small index -/

theorem cor_7_5_common_index_proof (n : ℕ) (hn : 1 ≤ n) (f g : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hg : ∀ k, 0 ≤ g k) (θ ε : ℝ) (hε : 0 < ε) (hθ : θ ≤ ε / 40)
    (hfm : (∑ k ∈ Finset.Icc 1 n, f k) / n ≤ θ) (hgm : (∑ k ∈ Finset.Icc 1 n, g k) / n ≤ θ) :
    ∃ k ∈ Finset.Icc 1 n, f k ≤ ε ∧ g k ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hlt : ∑ _k ∈ Finset.Icc 1 n, ε < ∑ k ∈ Finset.Icc 1 n, (f k + g k) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun k hk => ?_
    by_cases hfk : f k ≤ ε
    · have := hcon k hk hfk
      linarith [hf k]
    · push Not at hfk
      linarith [hg k]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, Finset.sum_add_distrib,
    nsmul_eq_mul] at hlt
  have hF := (div_le_iff₀ hnpos).mp hfm
  have hG := (div_le_iff₀ hnpos).mp hgm
  have hθn := mul_le_mul_of_nonneg_right hθ hnpos.le
  have hεn := mul_pos hnpos hε
  nlinarith

/-! ## Total variation by telescoping -/

theorem lemma_7_9_total_variation_proof (N : ℕ) (y c : ℕ → ℝ) (L : ℝ) (hy0 : y 0 ≤ 0)
    (hyN : -L ≤ y N) (hc : ∀ k < N, y (k + 1) - y k ≤ c k) (hc0 : ∀ k < N, 0 ≤ c k) :
    ∑ k ∈ Finset.range N, |y (k + 1) - y k| ≤ 2 * ∑ k ∈ Finset.range N, c k + L := by
  have hterm : ∀ k ∈ Finset.range N, |y (k + 1) - y k| ≤ 2 * c k - (y (k + 1) - y k) := by
    intro k hk
    have hkN := Finset.mem_range.mp hk
    have h1 := hc k hkN
    have hck0 := hc0 k hkN
    rw [abs_le]
    constructor <;> linarith
  calc ∑ k ∈ Finset.range N, |y (k + 1) - y k|
      ≤ ∑ k ∈ Finset.range N, (2 * c k - (y (k + 1) - y k)) := Finset.sum_le_sum hterm
    _ = 2 * ∑ k ∈ Finset.range N, c k - (y N - y 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ 2 * ∑ k ∈ Finset.range N, c k + L := by linarith

/-! ## Log-convexity of moments -/

theorem sec10_2_moments_logconvex_proof (n : ℕ) (x : Fin n → ℝ) (hx : ∀ l, 0 < x l) (j : ℕ)
    (hj : 1 ≤ j) :
    ((∑ l, (x l)⁻¹ ^ j) / n) ^ 2 ≤
      ((∑ l, (x l)⁻¹ ^ (j - 1)) / n) * ((∑ l, (x l)⁻¹ ^ (j + 1)) / n) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hcs : (∑ l, (x l)⁻¹ ^ (m + 1)) ^ 2 ≤
      (∑ l, (x l)⁻¹ ^ (m + 1 - 1)) * (∑ l, (x l)⁻¹ ^ (m + 1 + 1)) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_
    · intro l _
      exact pow_nonneg (inv_nonneg.mpr (hx l).le) _
    · intro l _
      exact pow_nonneg (inv_nonneg.mpr (hx l).le) _
    · intro l _
      rw [Nat.add_sub_cancel]
      exact le_of_eq (by ring)
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

theorem sec10_2_logconvex_limit_proof {ι : Type*} (L : Filter ι) [L.NeBot] (aΛ : ι → ℕ → ℝ)
    (a : ℕ → ℝ) (hlim : ∀ j, Tendsto (fun Λ => aΛ Λ j) L (𝓝 (a j)))
    (hlc : ∀ j, 1 ≤ j → ∀ᶠ Λ in L, aΛ Λ j ^ 2 ≤ aΛ Λ (j - 1) * aΛ Λ (j + 1)) (j : ℕ)
    (hj : 1 ≤ j) : a j ^ 2 ≤ a (j - 1) * a (j + 1) :=
  le_of_tendsto_of_tendsto ((hlim j).pow 2) ((hlim (j - 1)).mul (hlim (j + 1))) (hlc j hj)

/-- For a positive sequence that is log-convex from index 2 on, the ratios `a_{k+1}/a_k` are
at least `a_2/a_1`. -/
theorem finite_logconvex_ratio (a : ℕ → ℝ) (ha : ∀ j, 1 ≤ j → 0 < a j)
    (hlc : ∀ j, 2 ≤ j → a j ^ 2 ≤ a (j - 1) * a (j + 1)) (k : ℕ) (hk : 1 ≤ k) :
    a 2 / a 1 ≤ a (k + 1) / a k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine ih.trans ?_
    have h1 := ha k hk
    have hsucc := ha (k + 1) (by omega)
    have h := hlc (k + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    rw [div_le_div_iff₀ h1 hsucc]
    nlinarith [h]

theorem sec10_2_logconvex_lower_proof (a : ℕ → ℝ) (ha : ∀ j, 1 ≤ j → 0 < a j)
    (hlc : ∀ j, 2 ≤ j → a j ^ 2 ≤ a (j - 1) * a (j + 1)) (j : ℕ) (hj : 1 ≤ j) :
    a 1 * (a 2 / a 1) ^ (j - 1) ≤ a j := by
  have hr : 0 < a 2 / a 1 := div_pos (ha 2 (by norm_num)) (ha 1 le_rfl)
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 := ha k hk
    have hstep : a 2 / a 1 * a k ≤ a (k + 1) :=
      (le_div_iff₀ h1).mp (finite_logconvex_ratio a ha hlc k hk)
    calc a 1 * (a 2 / a 1) ^ (k + 1 - 1) = a 2 / a 1 * (a 1 * (a 2 / a 1) ^ (k - 1)) := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          ring
      _ ≤ a 2 / a 1 * a k := mul_le_mul_of_nonneg_left ih hr.le
      _ ≤ a (k + 1) := hstep

end IsingThermal
