-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingThermal.Proofs.PressureRoots
public import IsingThermal.Proofs.TaylorAll
public import IsingThermal.Proofs.Responses
public import IsingThermal.Proofs.Finite

/-!
# From finite-graph pressure to the magnetic response exponents

The pressure factors use the same root parameters in all orders. Inverting
the finite triangular system one order at a time gives the limiting moments
without assuming convergence of the individual roots or of a root measure.
-/

@[expose] public section

open Filter Topology

namespace IsingThermal

namespace PressureResponses

/-- Choose coefficients once, independently of the graph and temperature. -/
lemma coefficients :
    ∃ c : ℕ → ℕ → ℝ, c 1 1 = 1 ∧ (∀ j, 1 ≤ j → 0 < (-1 : ℝ) ^ (j-1) * c j j) ∧
      ∀ j, 1 ≤ j → ∀ x : ℝ, 0 < x →
        iteratedDeriv (2*j) (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) 0 =
          ∑ k ∈ Finset.Icc 1 j, c j k * x⁻¹ ^ k := by
  have hex : ∀ j : ℕ, ∃ row : ℕ → ℝ, 1 ≤ j →
      row j = (-1) ^ (j-1) * ((2*j).factorial : ℝ) / (2*j) ∧
      ∀ x : ℝ, 0 < x →
        iteratedDeriv (2*j) (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) 0 =
          ∑ k ∈ Finset.Icc 1 j, row k * x⁻¹ ^ k := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨row, hrow⟩ := sec10_2_taylor_coefficients_proof j hj
      exact ⟨row, fun _ => hrow⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose c hc using hex
  refine ⟨c, ?_, ?_, fun j hj => (hc j hj).2⟩
  · norm_num [(hc 1 le_rfl).1, Nat.factorial]
  · intro j hj
    rw [(hc j hj).1, ← mul_div_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
      one_pow, one_mul]
    have hj' : 0 < j := by omega
    have hf := Nat.factorial_pos (2*j)
    positivity

/-- A single root list gives every even derivative as a weighted moment sum. -/
lemma finite_expansion {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (β : ℝ) (hβ : 0 < β) (c : ℕ → ℕ → ℝ)
    (hc : ∀ j, 1 ≤ j → ∀ x : ℝ, 0 < x →
      iteratedDeriv (2*j) (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) 0 =
        ∑ k ∈ Finset.Icc 1 j, c j k * x⁻¹ ^ k) :
    ∃ x : Fin (Fintype.card V) → ℝ, (∀ i, 0 < x i ∧ x i ≤ 1) ∧
      ∀ j, 1 ≤ j →
        iteratedDeriv (2*j) (fun h => logPartition G β h / Fintype.card V) 0 =
          ∑ k ∈ Finset.Icc 1 j, c j k * ((∑ i, (x i)⁻¹ ^ k) / Fintype.card V) := by
  obtain ⟨x, hx, heq⟩ := sec10_2_pressure_roots_proof G β hβ
  refine ⟨x, hx, fun j hj => ?_⟩
  let g (i : Fin (Fintype.card V)) (h : ℝ) := Real.log (1 + Real.sinh h ^ 2 / x i) / 2
  have hpress : (fun h => logPartition G β h / Fintype.card V) =
      fun h => logPartition G β 0 / Fintype.card V + (∑ i, g i h) / Fintype.card V := by
    funext h
    have hroot := heq h
    rw [sub_div, div_mul_eq_div_div, Finset.sum_div _ _ 2] at hroot
    exact (sub_eq_iff_eq_add'.mp hroot)
  have smooth : ∀ i ∈ Finset.univ, ContDiffAt ℝ (↑(2*j : ℕ)) (g i) 0 := by
    intro i _
    unfold g
    fun_prop (disch := simp)
  rw [hpress, iteratedDeriv_const_add (by omega), iteratedDeriv_div_const,
      iteratedDeriv_fun_sum smooth]
  have hg (i : Fin (Fintype.card V)) : iteratedDeriv (2*j) (g i) 0 =
      ∑ k ∈ Finset.Icc 1 j, c j k * (x i)⁻¹ ^ k := hc j hj (x i) (hx i).1
  simp_rw [hg]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Convergence of the positive-order triangular sums determines each moment
successively. The zeroth moment is given separately for convenience. -/
lemma invert_limits (A : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hzero : ∀ n, A n 0 = 1)
    (hsign : ∀ j, 1 ≤ j → 0 < (-1 : ℝ) ^ (j-1) * c j j)
    (hd : ∀ j, 1 ≤ j → Tendsto (fun n => ∑ k ∈ Finset.Icc 1 j, c j k * A n k)
      atTop (𝓝 (d j))) :
    ∃ a : ℕ → ℝ, (∀ j, Tendsto (fun n => A n j) atTop (𝓝 (a j))) ∧
      ∀ j, 1 ≤ j → d j = ∑ k ∈ Finset.Icc 1 j, c j k * a k := by
  have hlim : ∀ j, ∃ b : ℝ, Tendsto (fun n => A n j) atTop (𝓝 b) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero =>
          exact ⟨1, by simp only [hzero]; exact tendsto_const_nhds⟩
      | succ j =>
          have hpos : 1 ≤ j+1 := by omega
          have hne : c (j+1) (j+1) ≠ 0 := right_ne_zero_of_mul (hsign _ hpos).ne'
          choose! b hb using ih
          have hsum : Tendsto (fun n => ∑ k ∈ Finset.Icc 1 j, c (j+1) k * A n k) atTop
              (𝓝 (∑ k ∈ Finset.Icc 1 j, c (j+1) k * b k)) :=
            tendsto_finsetSum _ fun k hk => (hb k (Nat.lt_succ_of_le
              (Finset.mem_Icc.mp hk).2)).const_mul _
          refine ⟨_, (((hd _ hpos).sub hsum).div_const (c (j+1) (j+1))).congr' ?_⟩
          refine Eventually.of_forall fun n => ?_
          simp only [Finset.sum_Icc_succ_top hpos, add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
  choose a ha using hlim
  refine ⟨a, ha, fun j hj => tendsto_nhds_unique (hd j hj) ?_⟩
  exact tendsto_finsetSum _ fun k _ => (ha k).const_mul _

/-- The root parameters lie in `(0,1]`, so every inverse moment is at least one. -/
lemma lower_moment {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (hx : ∀ i, 0 < x i ∧ x i ≤ 1) (k : ℕ) :
    1 ≤ (∑ i, (x i)⁻¹ ^ k) / m := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < m), one_mul]
  calc
    (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_pow₀ ((one_le_inv₀ (hx i).1).mpr (hx i).2)

/-- For fixed positive coupling, convergence of the pressure derivatives
implies convergence of the root moments. All orders use a common list in
each finite graph. -/
lemma limits (β : ℝ) (hβ : 0 < β) (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (G : (n : ℕ) → SimpleGraph (Fin (m n))) [∀ n, Fintype (G n).edgeSet]
    (d : ℕ → ℝ)
    (hlim : ∀ j : ℕ, 1 ≤ j → Tendsto (fun n => iteratedDeriv (2*j)
      (fun h => logPartition (G n) β h / m n) 0) atTop (𝓝 (d j)))
    (c : ℕ → ℕ → ℝ) (hsign : ∀ j, 1 ≤ j → 0 < (-1 : ℝ) ^ (j-1) * c j j)
    (hc : ∀ j, 1 ≤ j → ∀ x : ℝ, 0 < x →
      iteratedDeriv (2*j) (fun h => Real.log (1 + Real.sinh h ^ 2 / x) / 2) 0 =
        ∑ k ∈ Finset.Icc 1 j, c j k * x⁻¹ ^ k) :
    ∃ a : ℕ → ℝ, (∀ k, 1 ≤ a k) ∧ (∀ k, 1 ≤ k → a k ^ 2 ≤ a (k-1) * a (k+1)) ∧
      ∀ k, 1 ≤ k → d k = ∑ i ∈ Finset.Icc 1 k, c k i * a i := by
  choose x hx hexp using fun n => finite_expansion (G n) β hβ c hc
  let A (n k : ℕ) := (∑ i, (x n i)⁻¹ ^ k) / (Fintype.card (Fin (m n)) : ℝ)
  have hn (n : ℕ) : 0 < Fintype.card (Fin (m n)) := by simpa using hm n
  have hz (n : ℕ) : A n 0 = 1 := by
    simp only [A, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast (hm n).ne')
  have hd (j : ℕ) (hj : 1 ≤ j) :
      Tendsto (fun n => ∑ k ∈ Finset.Icc 1 j, c j k * A n k) atTop (𝓝 (d j)) := by
    apply (hlim j hj).congr'
    refine Eventually.of_forall fun n => ?_
    have eq := hexp n j hj
    simpa only [A, Fintype.card_fin] using eq
  obtain ⟨a, ha, heq⟩ := invert_limits A d c hz hsign hd
  refine ⟨a, fun k => ge_of_tendsto (ha k) ?_, ?_, heq⟩
  · exact Eventually.of_forall fun n => lower_moment (hn n) (x n) (hx n) k
  · apply sec10_2_logconvex_limit_proof atTop A a ha
    intro j hj
    exact Eventually.of_forall fun n =>
      sec10_2_moments_logconvex_proof _ (x n) (fun i => (hx n i).1) j hj

end PressureResponses

theorem thm_1_1_responses_from_pressure_proof (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E)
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
    PowerLaw (fun t => (-1 : ℝ) ^ (j - 1) * D j t) (-respExp Δ E j) := by
  classical
  obtain ⟨c, hc1, hsign, hc⟩ := PressureResponses.coefficients
  let fits (t : ℝ) (a : ℕ → ℝ) := (∀ k, 1 ≤ a k) ∧
    (∀ k, 1 ≤ k → a k ^ 2 ≤ a (k-1) * a (k+1)) ∧
    ∀ k, 1 ≤ k → D k t = ∑ i ∈ Finset.Icc 1 k, c k i * a i
  have hfit : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a, fits t a := by
    filter_upwards [hlim, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hβc)] with t ht hlt
    exact PressureResponses.limits (βc-t) (sub_pos.mpr hlt) m hm G (fun k => D k t) ht c hsign hc
  let a (t : ℝ) := if h : ∃ b, fits t b then h.choose else 0
  have ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), fits t (a t) := by
    filter_upwards [hfit] with t ht
    simpa only [a, ht, dite_true] using ht.choose_spec
  have ha1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), D 1 t = a t 1 := by
    filter_upwards [ha] with t ht
    simpa [hc1] using ht.2.2 1 le_rfl
  refine thm_1_1_responses_proof Δ E hp hpE hE (fun k t => a t k) D c
    (fun k hk => ha.mono fun _ ht => ht.2.2 k hk) hsign
    (fun k _ => ha.mono fun _ ht => zero_lt_one.trans_le (ht.1 k))
    (fun k hk => ha.mono fun _ ht => ht.2.1 k (by omega)) ?_ hD4 hDup j hj
  constructor
  · intro ε hε
    filter_upwards [ha1, hχ.1 ε hε] with t ht hle
    exact ht.symm.trans_le hle
  · intro ε hε
    filter_upwards [ha1, hχ.2 ε hε] with t ht hle
    exact hle.trans_eq ht

end IsingThermal
