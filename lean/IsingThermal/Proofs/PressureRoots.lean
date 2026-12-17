-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingThermal.Defs.Ising
public import IsingThermal.Proofs.LeeYang
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Finite-volume pressure from the zeros of the partition polynomial

Each choice of minus spins costs one factor of `exp(-2h)` per minus spin
and one of `exp(-2β)` per cut edge, relative to the all-plus configuration.
Count roots with their multiplicities, and distribute the factor `exp(nh)`
among the `n` linear factors before taking norms.
-/

@[expose] public section

namespace IsingThermal

namespace PressureRoots

open Polynomial Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]

/-- Number of discordant edges for the minus set `A`. -/
noncomputable def cut (A : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e => ¬ (e.toFinset ⊆ A) ∧ ¬ (e.toFinset ⊆ Aᶜ)).card

noncomputable def poly (β : ℝ) : ℂ[X] :=
  ∑ A ∈ (univ : Finset V).powerset,
    C ((Real.exp (-2 * β) : ℂ) ^ cut G A) * X ^ A.card

lemma eval_poly (β : ℝ) (z : ℂ) :
    (poly G β).eval z = ∑ A ∈ (univ : Finset V).powerset,
      z ^ A.card * (Real.exp (-2 * β) : ℂ) ^ cut G A := by
  rw [poly, eval_finsetSum]
  refine sum_congr rfl fun A _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]

/-- The only degree-`n` term is the configuration with every spin negative. -/
lemma poly_shape (β : ℝ) :
    (poly G β).Monic ∧ (poly G β).natDegree = Fintype.card V := by
  have hle : (poly G β).natDegree ≤ Fintype.card V := by
    unfold poly
    refine natDegree_sum_le_of_forall_le _ _ fun A _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (card_le_univ A)
  have hlead : (poly G β).coeff (Fintype.card V) = 1 := by
    rw [poly, finsetSum_coeff, sum_eq_single_of_mem univ (mem_powerset.mpr (Subset.refl _))]
    · rw [coeff_C_mul_X_pow]; simp [cut]
    · intro A _ hA
      have hne : Fintype.card V ≠ A.card := fun he => hA (eq_univ_of_card A he.symm)
      rw [coeff_C_mul_X_pow]; simp [hne]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hlead,
    natDegree_eq_of_le_of_coeff_ne_zero hle (hlead.trans_ne one_ne_zero)⟩

/-- At a positive real argument the polynomial is a sum of positive real terms. -/
lemma eval_positive (β z : ℝ) (hz : 0 < z) :
    ∃ r : ℝ, 0 < r ∧ (poly G β).eval (z : ℂ) = (r : ℂ) := by
  refine ⟨∑ A ∈ (univ : Finset V).powerset,
    z ^ A.card * Real.exp (-2 * β) ^ cut G A, ?_, ?_⟩
  · exact sum_pos (fun A _ => by positivity) ⟨∅, by simp⟩
  · rw [eval_poly]
    push_cast
    rfl

/-- Enumerate all linear factors, including multiplicities. -/
lemma roots (β : ℝ) (hβ : 0 < β) :
    ∃ ζ : Fin (Fintype.card V) → ℂ, (∀ i, ‖ζ i‖ = 1 ∧ ζ i ≠ 1) ∧
      ∀ z : ℂ, (poly G β).eval z = ∏ i, (z - ζ i) := by
  classical
  obtain ⟨hm, hd⟩ := poly_shape G β
  have hs := IsAlgClosed.splits (poly G β)
  have hcard : Fintype.card (poly G β).roots = Fintype.card V :=
    (Multiset.card_coe _).trans (hs.natDegree_eq_card_roots.symm.trans hd)
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i : ℂ), ?_, ?_⟩
  · intro i
    have hr : (poly G β).eval (e i : ℂ) = 0 :=
      IsRoot.def.mp ((mem_roots hm.ne_zero).mp (Multiset.coe_mem (x := e i)))
    constructor
    · rw [eval_poly] at hr
      exact sec10_2_finite_lee_yang_proof G _ (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith)) _ hr
    · intro h
      obtain ⟨r, hrpos, hrval⟩ := eval_positive G β 1 one_pos
      rw [Complex.ofReal_one] at hrval
      rw [show (e i : ℂ) = 1 from h, hrval] at hr
      exact hrpos.ne' (Complex.ofReal_eq_zero.mp hr)
  · intro z
    rw [hs.eval_eq_prod_roots_of_monic hm]
    refine Eq.trans ?_ (e.prod_comp (fun a : (poly G β).roots => z - (a : ℂ))).symm
    exact congrArg Multiset.prod ((poly G β).roots.map_univ (z - ·)).symm

/-- Convert an interaction or a field sum to the number of negative signs. -/
lemma signed_sum {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ a ∈ s, if p a then (-1 : ℝ) else 1) =
      (s.card : ℝ) - 2 * (s.filter p).card := by
  calc
    _ = ∑ a ∈ s, ((1 : ℝ) - 2 * (if p a then 1 else 0)) := by
      refine sum_congr rfl fun a _ => ?_
      split <;> norm_num
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp

/-- The real normalization includes the fair-sign measure and the all-plus energy. -/
noncomputable def prefactor (β : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ Fintype.card V * Real.exp (β * G.edgeFinset.card)

lemma partition_poly (β h : ℝ) :
    logPartition G β h =
      Real.log (prefactor G β * (Real.exp h ^ Fintype.card V *
        ‖(poly G β).eval (Real.exp (-2*h) : ℂ)‖)) := by
  have hnorm : ‖(poly G β).eval (Real.exp (-2*h) : ℂ)‖ =
      ∑ A ∈ (univ : Finset V).powerset, Real.exp (-2*h) ^ A.card *
        Real.exp (-2*β) ^ cut G A := by
    obtain ⟨r, hr, he⟩ := eval_positive G β _ (Real.exp_pos (-2*h))
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    apply Complex.ofReal_injective
    rw [← he, eval_poly]
    push_cast
    rfl
  rw [logPartition, hnorm, prefactor, mul_assoc]
  conv_rhs => rw [mul_sum, mul_sum]
  refine congrArg Real.log (congrArg (_ * ·) (sum_congr rfl fun A _ => ?_))
  have hA : (univ.filter (fun v => v ∈ A)) = A := by ext; simp
  rw [signed_sum, signed_sum, hA, card_univ, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  unfold cut
  congr 1
  ring

/-- Attach one copy of the positive exponential factor to each zero. -/
noncomputable def factor (h : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (-h) : ℂ) - (Real.exp h : ℂ) * z

lemma norm_product {n : ℕ} (ζ : Fin n → ℂ) (h : ℝ) :
    Real.exp h ^ n * ‖∏ i, ((Real.exp (-2*h) : ℂ) - ζ i)‖ =
      ∏ i, ‖factor h (ζ i)‖ := by
  have hfac (z : ℂ) : ‖factor h z‖ = Real.exp h * ‖(Real.exp (-2*h) : ℂ) - z‖ := by
    have he : (Real.exp h : ℂ) * (Real.exp (-2*h) : ℂ) = (Real.exp (-h) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show h + -2 * h = -h by ring]
    rw [factor, ← he, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  simp_rw [hfac]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, norm_prod]

/-- For a unit root `z`, this is the squared half-chord from `1` to `z`. -/
noncomputable def parameter (z : ℂ) : ℝ := (1 - z.re) / 2

lemma factor_sq (h : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖factor h z‖ ^ 2 = 4 * (Real.sinh h ^ 2 + parameter z) := by
  have hexp : Real.exp (-h) * Real.exp h = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [factor, Complex.sq_norm, Complex.normSq_sub, map_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal, ← Complex.sq_norm z, hz, Real.sinh_eq, parameter]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
  linear_combination 2 * (1 - z.re) * hexp

lemma parameter_bounds (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    0 < parameter z ∧ parameter z ≤ 1 := by
  constructor
  · have hzero := factor_sq 0 z hz
    simp only [factor, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
      Real.sinh_zero] at hzero
    have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
    linarith
  · have habs := (Complex.abs_re_le_norm z).trans_eq hz
    unfold parameter
    linarith [(abs_le.mp habs).1]

lemma factor_pos (h : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    0 < ‖factor h z‖ := by
  have hp := (parameter_bounds z hz hne).1
  have hs := factor_sq h z hz
  exact lt_of_le_of_ne (norm_nonneg _) (by intro he; rw [← he] at hs; nlinarith [sq_nonneg (Real.sinh h)])

lemma log_factor (h : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    2 * (Real.log ‖factor h z‖ - Real.log ‖factor 0 z‖) =
      Real.log (1 + Real.sinh h ^ 2 / parameter z) := by
  have hp := (parameter_bounds z hz hne).1
  have hr : 1 + Real.sinh h ^ 2 / parameter z = ‖factor h z‖ ^ 2 / ‖factor 0 z‖ ^ 2 := by
    rw [factor_sq h z hz, factor_sq 0 z hz, Real.sinh_zero]
    field_simp
    ring
  rw [hr, Real.log_div (pow_ne_zero _ (factor_pos h z hz hne).ne')
    (pow_ne_zero _ (factor_pos 0 z hz hne).ne'), Real.log_pow, Real.log_pow]
  norm_num
  ring

end PressureRoots

open PressureRoots

theorem sec10_2_pressure_roots_proof {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (β : ℝ) (hβ : 0 < β) :
    ∃ x : Fin (Fintype.card V) → ℝ, (∀ l, 0 < x l ∧ x l ≤ 1) ∧ ∀ h : ℝ,
      (logPartition G β h - logPartition G β 0) / Fintype.card V =
        (∑ l, Real.log (1 + Real.sinh h ^ 2 / x l)) / (2 * Fintype.card V) := by
  obtain ⟨ζ, hz, heval⟩ := PressureRoots.roots G β hβ
  have bounds (i) := parameter_bounds (ζ i) (hz i).1 (hz i).2
  refine ⟨fun i => parameter (ζ i), bounds, fun h => ?_⟩
  have hlog (u : ℝ) : logPartition G β u =
      Real.log (prefactor G β) + ∑ i, Real.log ‖factor u (ζ i)‖ := by
    have hpre : 0 < prefactor G β := by unfold prefactor; positivity
    have hnz (i) (_ : i ∈ Finset.univ) : ‖factor u (ζ i)‖ ≠ 0 :=
      (factor_pos u (ζ i) (hz i).1 (hz i).2).ne'
    rw [partition_poly, heval, norm_product, Real.log_mul hpre.ne' (Finset.prod_ne_zero_iff.mpr hnz),
      Real.log_prod hnz]
  have hsum : (∑ i, Real.log (1 + Real.sinh h ^ 2 / parameter (ζ i))) =
      2 * (logPartition G β h - logPartition G β 0) := by
    rw [hlog, hlog, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (log_factor h (ζ i) (hz i).1 (hz i).2).symm
  rw [hsum, div_mul_eq_div_div, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

end IsingThermal
