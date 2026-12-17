-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingThermal.Defs.Exponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Power laws of the magnetic responses and of the magnetization

Logarithmic power-law bookkeeping as `t ↓ 0`:

* a toolkit for the one-sided laws `PowerLawLE` and `PowerLawGE` (constants are absorbed, the
  laws are stable under sums, products, quotients, powers and subtraction of a lower-order term);
* triangular inversion: if `D_j = ∑_{k ≤ j} c_{jk} a_k` with `(-1)^{j-1} c_{jj} > 0`, strictly
  increasing exponents `e_j`, `|D_j| ≤ t^{-e_j+o(1)}` and `a_j ≥ t^{-e_j+o(1)}`, then both `a_j`
  and `(-1)^{j-1} D_j` are `t^{-e_j+o(1)}`;
* the even magnetic responses `(-1)^{j-1} D_j = t^{-ν(2jy_h-3)+o(1)}`, from the susceptibility,
  the fourth response and log-convexity of the root moments;
* the magnetization `m = t^{w(q)+o(1)}` along the path `h = t^{q+o(1)}`.
-/

@[expose] public section

open Filter Topology Set

namespace IsingThermal

/-! ### Toolkit -/

private theorem responses_ev_Ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT one_pos

/-- `t^ε → 0` as `t ↓ 0` for `ε > 0`. -/
private theorem responses_ev_rpow_lt {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ ε < C := by
  have hc := Real.continuousAt_rpow_const 0 ε (Or.inr hε.le)
  have h0 : (0 : ℝ) ^ ε = 0 := Real.zero_rpow hε.ne'
  rw [ContinuousAt, h0] at hc
  exact Filter.Tendsto.eventually_lt_const hC (hc.mono_left nhdsWithin_le_nhds)

/-- For `0 < t < 1`, `t^y ≤ t^x` whenever `x ≤ y`. -/
private theorem responses_rpow_anti {t x y : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hxy : x ≤ y) :
    t ^ y ≤ t ^ x :=
  Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hxy

/-- An upper law with an arbitrary constant is an upper law. -/
private theorem responses_LE_of_const {f : ℝ → ℝ} {e : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ C * t ^ (e - ε)) :
    PowerLawLE f e := by
  intro ε hε
  obtain ⟨C, hC⟩ := h (ε / 2) (by positivity)
  filter_upwards [hC, responses_ev_Ioo,
    responses_ev_rpow_lt (ε := ε / 2) (C := 1 / (|C| + 1)) (by positivity) (by positivity)]
    with t hft ht hsmall
  have htpos := ht.1
  have hsplit : t ^ (e - ε / 2) = t ^ (ε / 2) * t ^ (e - ε) := by
    rw [← Real.rpow_add htpos]; congr 1; ring
  have hpos : 0 < t ^ (e - ε) := Real.rpow_pos_of_pos htpos _
  have hp2 : 0 < t ^ (ε / 2) := Real.rpow_pos_of_pos htpos _
  have h1 : C * t ^ (ε / 2) ≤ 1 := by
    have ha : C * t ^ (ε / 2) ≤ |C| * t ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hp2.le
    have hb : |C| * t ^ (ε / 2) ≤ |C| * (1 / (|C| + 1)) :=
      mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg C)
    have hc : |C| * (1 / (|C| + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  calc f t ≤ C * t ^ (e - ε / 2) := hft
    _ = (C * t ^ (ε / 2)) * t ^ (e - ε) := by rw [hsplit]; ring
    _ ≤ 1 * t ^ (e - ε) := mul_le_mul_of_nonneg_right h1 hpos.le
    _ = t ^ (e - ε) := one_mul _

/-- A lower law with an arbitrary positive constant is a lower law. -/
private theorem responses_GE_of_const {f : ℝ → ℝ} {e : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ (e + ε) ≤ f t) :
    PowerLawGE f e := by
  intro ε hε
  obtain ⟨C, hCpos, hC⟩ := h (ε / 2) (by positivity)
  filter_upwards [hC, responses_ev_Ioo, responses_ev_rpow_lt (ε := ε / 2) (by positivity) hCpos]
    with t hft ht hsmall
  have htpos := ht.1
  have hsplit : t ^ (e + ε) = t ^ (ε / 2) * t ^ (e + ε / 2) := by
    rw [← Real.rpow_add htpos]; congr 1; ring
  have hpos : 0 < t ^ (e + ε / 2) := Real.rpow_pos_of_pos htpos _
  calc t ^ (e + ε) = t ^ (ε / 2) * t ^ (e + ε / 2) := hsplit
    _ ≤ C * t ^ (e + ε / 2) := mul_le_mul_of_nonneg_right hsmall.le hpos.le
    _ ≤ f t := hft

/-- A function with a lower power law is eventually positive. -/
private theorem responses_GE_pos {f : ℝ → ℝ} {e : ℝ} (hf : PowerLawGE f e) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  filter_upwards [hf 1 one_pos, responses_ev_Ioo] with t h ht
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos ht.1 _) h

private theorem responses_LE_mono {f g : ℝ → ℝ} {e : ℝ}
    (hgf : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ f t) (hf : PowerLawLE f e) : PowerLawLE g e := by
  intro ε hε
  filter_upwards [hgf, hf ε hε] with t h1 h2
  exact h1.trans h2

private theorem responses_GE_mono {f g : ℝ → ℝ} {e : ℝ}
    (hfg : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t) (hf : PowerLawGE f e) : PowerLawGE g e := by
  intro ε hε
  filter_upwards [hfg, hf ε hε] with t h1 h2
  exact h2.trans h1

/-- An upper law with exponent `e` implies one with any smaller exponent. -/
private theorem responses_LE_exp {f : ℝ → ℝ} {e e' : ℝ} (h : e' ≤ e) (hf : PowerLawLE f e) :
    PowerLawLE f e' := by
  intro ε hε
  filter_upwards [hf ε hε, responses_ev_Ioo] with t h1 ht
  exact h1.trans (responses_rpow_anti ht (by linarith))

private theorem responses_LE_const_mul {f : ℝ → ℝ} {e c : ℝ} (hc : 0 ≤ c)
    (hf : PowerLawLE f e) : PowerLawLE (fun t => c * f t) e := by
  apply responses_LE_of_const
  intro ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hf ε hε] with t h
  exact mul_le_mul_of_nonneg_left h hc

private theorem responses_GE_const_mul {f : ℝ → ℝ} {e c : ℝ} (hc : 0 < c)
    (hf : PowerLawGE f e) : PowerLawGE (fun t => c * f t) e := by
  apply responses_GE_of_const
  intro ε hε
  refine ⟨c, hc, ?_⟩
  filter_upwards [hf ε hε] with t h
  exact mul_le_mul_of_nonneg_left h hc.le

private theorem responses_LE_add {f g : ℝ → ℝ} {e : ℝ} (hf : PowerLawLE f e)
    (hg : PowerLawLE g e) : PowerLawLE (fun t => f t + g t) e := by
  apply responses_LE_of_const
  intro ε hε
  refine ⟨2, ?_⟩
  filter_upwards [hf ε hε, hg ε hε] with t h1 h2
  linarith

private theorem responses_LE_zero (e : ℝ) : PowerLawLE (fun _ => 0) e := by
  intro ε _
  filter_upwards [responses_ev_Ioo] with t ht
  exact (Real.rpow_pos_of_pos ht.1 _).le

private theorem responses_LE_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {e : ℝ}
    (h : ∀ k ∈ s, PowerLawLE (f k) e) : PowerLawLE (fun t => ∑ k ∈ s, f k t) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using responses_LE_zero e
  | insert a s ha ih =>
    have hsum := responses_LE_add (h a (Finset.mem_insert_self a s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    simpa [Finset.sum_insert ha] using hsum

private theorem responses_LE_mul {f g : ℝ → ℝ} {x y : ℝ} (hf : PowerLawLE f x)
    (hg : PowerLawLE g y) (hf0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f t)
    (hg0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ g t) : PowerLawLE (fun t => f t * g t) (x + y) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (by positivity), hg (ε / 2) (by positivity), hf0, hg0,
    responses_ev_Ioo] with t h1 h2 h3 h4 ht
  have hsplit : t ^ (x + y - ε) = t ^ (x - ε / 2) * t ^ (y - ε / 2) := by
    rw [← Real.rpow_add ht.1]; congr 1; ring
  rw [hsplit]
  exact mul_le_mul h1 h2 h4 (Real.rpow_pos_of_pos ht.1 _).le

private theorem responses_GE_mul {f g : ℝ → ℝ} {x y : ℝ} (hf : PowerLawGE f x)
    (hg : PowerLawGE g y) : PowerLawGE (fun t => f t * g t) (x + y) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (by positivity), hg (ε / 2) (by positivity), responses_ev_Ioo]
    with t h1 h2 ht
  have hsplit : t ^ (x + y + ε) = t ^ (x + ε / 2) * t ^ (y + ε / 2) := by
    rw [← Real.rpow_add ht.1]; congr 1; ring
  rw [hsplit]
  exact mul_le_mul h1 h2 (Real.rpow_pos_of_pos ht.1 _).le
    ((Real.rpow_pos_of_pos ht.1 _).le.trans h1)

private theorem responses_GE_one : PowerLawGE (fun _ => (1 : ℝ)) 0 := by
  intro ε hε
  filter_upwards [responses_ev_Ioo] with t ht
  rw [zero_add]
  exact Real.rpow_le_one ht.1.le ht.2.le hε.le

private theorem responses_GE_pow {f : ℝ → ℝ} {x : ℝ} (hf : PowerLawGE f x) (n : ℕ) :
    PowerLawGE (fun t => f t ^ n) (n * x) := by
  induction n with
  | zero => simpa using responses_GE_one
  | succ n ih =>
    have hmul := responses_GE_mul ih hf
    have hexp : (n : ℝ) * x + x = ((n + 1 : ℕ) : ℝ) * x := by push_cast; ring
    rw [hexp] at hmul
    simpa [pow_succ] using hmul

private theorem responses_GE_div {f g : ℝ → ℝ} {x y : ℝ} (hf : PowerLawGE f x)
    (hg : PowerLawLE g y) (hg0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t) :
    PowerLawGE (fun t => f t / g t) (x - y) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (by positivity), hg (ε / 2) (by positivity), hg0,
    responses_ev_Ioo] with t h1 h2 h3 ht
  have hsplit : t ^ (x - y + ε) = t ^ (x + ε / 2) / t ^ (y - ε / 2) := by
    rw [← Real.rpow_sub ht.1]; congr 1; ring
  rw [hsplit]
  exact div_le_div₀ ((Real.rpow_pos_of_pos ht.1 _).le.trans h1) h1 h3 h2

/-- Subtracting a lower-order term keeps a lower law. -/
private theorem responses_GE_sub {f g : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hf : PowerLawGE f x) (hg : PowerLawLE g y) : PowerLawGE (fun t => f t - g t) x := by
  apply responses_GE_of_const
  intro ε hε
  have hδpos : 0 < min ε ((y - x) / 3) := lt_min hε (by linarith)
  have hδε : min ε ((y - x) / 3) ≤ ε := min_le_left _ _
  have hδg : min ε ((y - x) / 3) ≤ (y - x) / 3 := min_le_right _ _
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [hf _ hδpos, hg ((y - x) / 3) (by linarith), responses_ev_Ioo,
    responses_ev_rpow_lt (ε := (y - x) / 3) (C := 1 / 2) (by linarith) (by norm_num)]
    with t h1 h2 ht hsmall
  set δ := min ε ((y - x) / 3)
  have hpos : 0 < t ^ (x + δ) := Real.rpow_pos_of_pos ht.1 _
  have hg' : g t ≤ t ^ ((y - x) / 3) * t ^ (x + δ) := by
    rw [← Real.rpow_add ht.1]
    exact h2.trans (responses_rpow_anti ht (by linarith))
  have hcmp : t ^ (x + ε) ≤ t ^ (x + δ) := responses_rpow_anti ht (by linarith)
  have hhalf : t ^ ((y - x) / 3) * t ^ (x + δ) ≤ 1 / 2 * t ^ (x + δ) :=
    mul_le_mul_of_nonneg_right hsmall.le hpos.le
  linarith

private theorem responses_LE_max {f : ℝ → ℝ} {x y : ℝ} (hx : PowerLawLE f x)
    (hy : PowerLawLE f y) : PowerLawLE f (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

/-! ### Finite sums -/

private theorem responses_sum_Icc_split (F : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ Finset.Icc 1 j, F k = F j + ∑ k ∈ Finset.Ico 1 j, F k := by
  rw [Finset.Icc_eq_cons_Ico hj, Finset.sum_cons]

private theorem responses_abs_sum_le (c a : ℕ → ℝ) (s : Finset ℕ) (ha : ∀ k ∈ s, 0 < a k) :
    |∑ k ∈ s, c k * a k| ≤ ∑ k ∈ s, |c k| * a k := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
  rw [abs_mul, abs_of_pos (ha k hk)]

private theorem responses_abs_sign_mul (n : ℕ) (x : ℝ) : |(-1 : ℝ) ^ n * x| = |x| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem responses_ev_pos_Ico (a : ℕ → ℝ → ℝ) (e : ℕ → ℝ)
    (hlow : ∀ j, 1 ≤ j → PowerLawGE (a j) (-e j)) (j : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.Ico 1 j, 0 < a k t := by
  rw [Filter.eventually_all_finset]
  intro k hk
  exact responses_GE_pos (hlow k (Finset.mem_Ico.mp hk).1)

/-! ### Triangular inversion -/

/-- The upper bounds `a_j ≤ t^{-e_j+o(1)}`, by strong induction on `j`. -/
private theorem responses_tri_upper (a D : ℕ → ℝ → ℝ) (c : ℕ → ℕ → ℝ) (e : ℕ → ℝ)
    (hD : ∀ j, 1 ≤ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), D j t = ∑ k ∈ Finset.Icc 1 j, c j k * a k t)
    (hsign : ∀ j, 1 ≤ j → 0 < (-1 : ℝ) ^ (j - 1) * c j j) (he : StrictMono e)
    (hDup : ∀ j, 1 ≤ j → PowerLawLE (fun t => |D j t|) (-e j))
    (hlow : ∀ j, 1 ≤ j → PowerLawGE (a j) (-e j)) :
    ∀ j, 1 ≤ j → PowerLawLE (a j) (-e j) := by
  intro j
  refine Nat.strong_induction_on j ?_
  intro j ih hj
  have hccpos : 0 < (-1 : ℝ) ^ (j - 1) * c j j := hsign j hj
  have hsumLE : PowerLawLE (fun t => ∑ k ∈ Finset.Ico 1 j, |c j k| * a k t) (-e j) := by
    apply responses_LE_sum
    intro k hk
    obtain ⟨hk1, hkj⟩ := Finset.mem_Ico.mp hk
    have hek : e k < e j := he hkj
    exact responses_LE_exp (by linarith)
      (responses_LE_const_mul (abs_nonneg _) (ih k hkj hk1))
  have hRHS := responses_LE_const_mul (c := 1 / ((-1 : ℝ) ^ (j - 1) * c j j))
    (by positivity) (responses_LE_add (hDup j hj) hsumLE)
  refine responses_LE_mono ?_ hRHS
  filter_upwards [hD j hj, responses_ev_pos_Ico a e hlow j] with t hDt hposk
  rw [responses_sum_Icc_split _ hj] at hDt
  have habs := responses_abs_sum_le (c j) (fun k => a k t) _ hposk
  have key : (-1 : ℝ) ^ (j - 1) * c j j * a j t = (-1 : ℝ) ^ (j - 1) * D j t -
      (-1 : ℝ) ^ (j - 1) * ∑ k ∈ Finset.Ico 1 j, c j k * a k t := by
    rw [hDt]; ring
  have h1 : (-1 : ℝ) ^ (j - 1) * D j t ≤ |D j t| :=
    (le_abs_self _).trans (responses_abs_sign_mul _ _).le
  have h2 : -((-1 : ℝ) ^ (j - 1) * ∑ k ∈ Finset.Ico 1 j, c j k * a k t) ≤
      ∑ k ∈ Finset.Ico 1 j, |c j k| * a k t :=
    (neg_le_abs _).trans ((responses_abs_sign_mul _ _).le.trans habs)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hccpos]
  linarith

theorem sec10_2_triangular_proof (a D : ℕ → ℝ → ℝ) (c : ℕ → ℕ → ℝ) (e : ℕ → ℝ)
    (hD : ∀ j, 1 ≤ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), D j t = ∑ k ∈ Finset.Icc 1 j, c j k * a k t)
    (hsign : ∀ j, 1 ≤ j → 0 < (-1 : ℝ) ^ (j - 1) * c j j) (he : StrictMono e)
    (hDup : ∀ j, 1 ≤ j → PowerLawLE (fun t => |D j t|) (-e j))
    (hlow : ∀ j, 1 ≤ j → PowerLawGE (a j) (-e j)) (j : ℕ) (hj : 1 ≤ j) :
    PowerLaw (a j) (-e j) ∧ PowerLaw (fun t => (-1 : ℝ) ^ (j - 1) * D j t) (-e j) := by
  have hup := responses_tri_upper a D c e hD hsign he hDup hlow
  refine ⟨⟨hup j hj, hlow j hj⟩, ⟨?_, ?_⟩⟩
  · refine responses_LE_mono ?_ (hDup j hj)
    exact Filter.Eventually.of_forall fun t =>
      (le_abs_self _).trans (responses_abs_sign_mul _ _).le
  · have hccpos : 0 < (-1 : ℝ) ^ (j - 1) * c j j := hsign j hj
    have hsumLE : PowerLawLE (fun t => ∑ k ∈ Finset.Ico 1 j, |c j k| * a k t)
        (-e (j - 1)) := by
      apply responses_LE_sum
      intro k hk
      obtain ⟨hk1, hkj⟩ := Finset.mem_Ico.mp hk
      have hek : e k ≤ e (j - 1) := he.monotone (by omega)
      exact responses_LE_exp (by linarith)
        (responses_LE_const_mul (abs_nonneg _) (hup k hk1))
    have hlt : -e j < -e (j - 1) := by
      have := he (show j - 1 < j by omega); linarith
    have hmain := responses_GE_sub hlt (responses_GE_const_mul hccpos (hlow j hj)) hsumLE
    refine responses_GE_mono ?_ hmain
    filter_upwards [hD j hj, responses_ev_pos_Ico a e hlow j] with t hDt hposk
    rw [responses_sum_Icc_split _ hj] at hDt
    have habs := responses_abs_sum_le (c j) (fun k => a k t) _ hposk
    have key : (-1 : ℝ) ^ (j - 1) * D j t = (-1 : ℝ) ^ (j - 1) * c j j * a j t +
        (-1 : ℝ) ^ (j - 1) * ∑ k ∈ Finset.Ico 1 j, c j k * a k t := by
      rw [hDt]; ring
    have h2 : -((-1 : ℝ) ^ (j - 1) * ∑ k ∈ Finset.Ico 1 j, c j k * a k t) ≤
        ∑ k ∈ Finset.Ico 1 j, |c j k| * a k t :=
      (neg_le_abs _).trans ((responses_abs_sign_mul _ _).le.trans habs)
    linarith

/-! ### Log-convex sequences -/

/-- For a positive sequence, log-convex on `2 ≤ i ≤ J`, the ratios `b_{i+1}/b_i` are at least
`b_2/b_1` for `1 ≤ i < J`. -/
private theorem responses_logconvex_ratio (b : ℕ → ℝ) (J : ℕ)
    (hpos : ∀ i ∈ Finset.Icc 1 J, 0 < b i)
    (hlc : ∀ i ∈ Finset.Icc 2 J, b i ^ 2 ≤ b (i - 1) * b (i + 1)) :
    ∀ i, 1 ≤ i → i + 1 ≤ J → b 2 / b 1 * b i ≤ b (i + 1) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro hJ
    rw [div_mul_cancel₀ _ (hpos 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).ne']
  | succ n hn ih =>
    intro hJ
    have h1 := ih (by omega)
    have hn0 : 0 < b n := hpos n (Finset.mem_Icc.mpr ⟨hn, by omega⟩)
    have hn1 : 0 < b (n + 1) := hpos (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hl := hlc (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.add_sub_cancel] at hl
    have hm := mul_le_mul_of_nonneg_left h1 hn1.le
    have hprod : b 2 / b 1 * b (n + 1) * b n ≤ b (n + 1 + 1) * b n := by
      nlinarith
    exact le_of_mul_le_mul_right hprod hn0

/-- For a positive sequence, log-convex on `2 ≤ i ≤ J`: `b_i ≥ b_1 (b_2/b_1)^{i-1}` for
`1 ≤ i ≤ J`. -/
private theorem responses_logconvex_lower (b : ℕ → ℝ) (J : ℕ)
    (hpos : ∀ i ∈ Finset.Icc 1 J, 0 < b i)
    (hlc : ∀ i ∈ Finset.Icc 2 J, b i ^ 2 ≤ b (i - 1) * b (i + 1)) :
    ∀ i, 1 ≤ i → i ≤ J → b 1 * (b 2 / b 1) ^ (i - 1) ≤ b i := by
  have hratio := responses_logconvex_ratio b J hpos hlc
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; simp
  | succ n hn ih =>
    intro hJ
    have h1 := ih (by omega)
    have h2 := hratio n hn hJ
    have hb1 : 0 < b 1 := hpos 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hb2 : 0 < b 2 := hpos 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hr : 0 ≤ b 2 / b 1 := (div_pos hb2 hb1).le
    rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
    calc b 1 * ((b 2 / b 1) ^ (n - 1) * (b 2 / b 1))
        = b 2 / b 1 * (b 1 * (b 2 / b 1) ^ (n - 1)) := by ring
      _ ≤ b 2 / b 1 * b n := mul_le_mul_of_nonneg_left h1 hr
      _ ≤ b (n + 1) := h2

/-! ### The exponents -/

private theorem responses_exps (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E) (hE : E < 3) :
    0 < nuExp E ∧ 0 < yh Δ ∧ 0 < 3 - pExp Δ := by
  unfold pExp at hp hpE
  refine ⟨?_, ?_, ?_⟩
  · unfold nuExp; apply div_pos one_pos; linarith
  · unfold yh; linarith
  · unfold pExp; linarith

private theorem responses_respExp_strictMono (Δ E : ℝ) (hν : 0 < nuExp E) (hy : 0 < yh Δ) :
    StrictMono (respExp Δ E) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold respExp
  push_cast
  nlinarith [mul_pos hν hy]

private theorem responses_respExp_one (Δ E : ℝ) : respExp Δ E 1 = gammaExp Δ E := by
  unfold respExp gammaExp pExp yh
  push_cast
  ring

private theorem responses_respExp_lin (Δ E : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    -respExp Δ E 1 + ((j - 1 : ℕ) : ℝ) * (-respExp Δ E 2 - -respExp Δ E 1) = -respExp Δ E j := by
  unfold respExp
  rw [Nat.cast_sub hj]
  push_cast
  ring

/-- The fourth response gives the lower law of `a_2`. -/
private theorem responses_a2_lower (Δ E : ℝ) (a D : ℕ → ℝ → ℝ) (c : ℕ → ℕ → ℝ)
    (hν : 0 < nuExp E) (hy : 0 < yh Δ)
    (hD : ∀ j, 1 ≤ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), D j t = ∑ k ∈ Finset.Icc 1 j, c j k * a k t)
    (hsign : ∀ j, 1 ≤ j → 0 < (-1 : ℝ) ^ (j - 1) * c j j)
    (h1 : PowerLaw (a 1) (-respExp Δ E 1))
    (hD4 : PowerLawGE (fun t => -D 2 t) (-respExp Δ E 2)) :
    PowerLawGE (a 2) (-respExp Δ E 2) := by
  have hc22 : 0 < -c 2 2 := by
    have h := hsign 2 (by norm_num)
    norm_num at h
    linarith
  have hlt : -respExp Δ E 2 < -respExp Δ E 1 := by
    have := responses_respExp_strictMono Δ E hν hy (show 1 < 2 by norm_num); linarith
  have hmain := responses_GE_const_mul (c := 1 / -c 2 2) (by positivity)
    (responses_GE_sub hlt hD4 (responses_LE_const_mul (abs_nonneg (c 2 1)) h1.1))
  refine responses_GE_mono ?_ hmain
  filter_upwards [hD 2 (by norm_num), responses_GE_pos h1.2] with t hDt ha1
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by norm_num)] at hDt
  have hm := mul_le_mul_of_nonneg_right (neg_abs_le (c 2 1)) ha1.le
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc22]
  linarith

theorem thm_1_1_responses_proof (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E) (hE : E < 3)
    (a D : ℕ → ℝ → ℝ) (c : ℕ → ℕ → ℝ)
    (hD : ∀ j, 1 ≤ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), D j t = ∑ k ∈ Finset.Icc 1 j, c j k * a k t)
    (hsign : ∀ j, 1 ≤ j → 0 < (-1 : ℝ) ^ (j - 1) * c j j)
    (hapos : ∀ j, 1 ≤ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a j t)
    (hlc : ∀ j, 2 ≤ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), a j t ^ 2 ≤ a (j - 1) t * a (j + 1) t)
    (hχ : PowerLaw (a 1) (-gammaExp Δ E))
    (hD4 : PowerLawGE (fun t => -D 2 t) (-respExp Δ E 2))
    (hDup : ∀ j, 1 ≤ j → PowerLawLE (fun t => |D j t|) (-respExp Δ E j)) (j : ℕ) (hj : 1 ≤ j) :
    PowerLaw (fun t => (-1 : ℝ) ^ (j - 1) * D j t) (-respExp Δ E j) := by
  obtain ⟨hν, hy, -⟩ := responses_exps Δ E hp hpE hE
  have h1 : PowerLaw (a 1) (-respExp Δ E 1) := by
    rw [responses_respExp_one]; exact hχ
  have h2 := responses_a2_lower Δ E a D c hν hy hD hsign h1 hD4
  have hlow : ∀ i, 1 ≤ i → PowerLawGE (a i) (-respExp Δ E i) := by
    intro i hi
    have hr := responses_GE_div h2 h1.1 (responses_GE_pos h1.2)
    have hprod := responses_GE_mul h1.2 (responses_GE_pow hr (i - 1))
    rw [responses_respExp_lin Δ E i hi] at hprod
    refine responses_GE_mono ?_ hprod
    have hposI : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.Icc 1 i, 0 < a k t := by
      rw [Filter.eventually_all_finset]
      intro k hk
      exact hapos k (Finset.mem_Icc.mp hk).1
    have hlcI : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.Icc 2 i,
        a k t ^ 2 ≤ a (k - 1) t * a (k + 1) t := by
      rw [Filter.eventually_all_finset]
      intro k hk
      exact hlc k (Finset.mem_Icc.mp hk).1
    filter_upwards [hposI, hlcI] with t hpt hlt
    exact responses_logconvex_lower (fun k => a k t) i hpt hlt i hi le_rfl
  exact (sec10_2_triangular_proof a D c (respExp Δ E) hD hsign
    (responses_respExp_strictMono Δ E hν hy) hDup hlow j hj).2

/-! ### The magnetization along a power path -/

/-- `q - min(ν, q/y_h)(3 - p) = w(q)`. -/
private theorem responses_path_identity (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E)
    (hE : E < 3) (q : ℝ) :
    q - min (nuExp E) (q / yh Δ) * (3 - pExp Δ) = wExp Δ E q := by
  obtain ⟨-, hy, hd⟩ := responses_exps Δ E hp hpE hE
  have hdiff : q * Δ / yh Δ = q - q / yh Δ * (3 - pExp Δ) := by
    have hy' : yh Δ ≠ 0 := hy.ne'
    field_simp
    unfold yh pExp
    ring
  unfold wExp gammaExp
  rcases le_total (nuExp E) (q / yh Δ) with h | h
  · rw [min_eq_left h, max_eq_left]
    · ring
    · rw [hdiff]; nlinarith [mul_le_mul_of_nonneg_right h hd.le]
  · rw [min_eq_right h, max_eq_right]
    · exact hdiff.symm
    · rw [hdiff]; nlinarith [mul_le_mul_of_nonneg_right h hd.le]

/-- If `h = t^{q+o(1)}` and `m ≤ h^{κ-ε}` eventually for each `ε > 0`, then
`m ≤ t^{qκ+o(1)}`. -/
private theorem responses_LE_rpow_family {hf m : ℝ → ℝ} {q κ : ℝ} (hq : 0 < q) (hκ : 0 < κ)
    (hh : PowerLaw hf q)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), m t ≤ hf t ^ (κ - ε)) :
    PowerLawLE m (q * κ) := by
  intro ε hε
  have hqk : 0 < q + κ := by linarith
  have hδpos : 0 < min (κ / 2) (ε / (q + κ)) := lt_min (by linarith) (div_pos hε hqk)
  have hδκ : min (κ / 2) (ε / (q + κ)) ≤ κ / 2 := min_le_left _ _
  have hδε' : min (κ / 2) (ε / (q + κ)) ≤ ε / (q + κ) := min_le_right _ _
  set δ := min (κ / 2) (ε / (q + κ))
  have hδε : δ * (q + κ) ≤ ε := by
    calc δ * (q + κ) ≤ ε / (q + κ) * (q + κ) := mul_le_mul_of_nonneg_right hδε' hqk.le
      _ = ε := div_mul_cancel₀ _ hqk.ne'
  filter_upwards [hup δ hδpos, hh.1 δ hδpos, responses_GE_pos hh.2, responses_ev_Ioo]
    with t h1 h2 h3 ht
  have hkd : 0 ≤ κ - δ := by linarith
  calc m t ≤ hf t ^ (κ - δ) := h1
    _ ≤ (t ^ (q - δ)) ^ (κ - δ) := Real.rpow_le_rpow h3.le h2 hkd
    _ = t ^ ((q - δ) * (κ - δ)) := (Real.rpow_mul ht.1.le _ _).symm
    _ ≤ t ^ (q * κ - ε) := responses_rpow_anti ht (by nlinarith [mul_self_nonneg δ])

theorem thm_1_1_magnetization_path_proof (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E)
    (hE : E < 3) (q : ℝ) (hq : 0 < q) (hf χ m : ℝ → ℝ) (hh : PowerLaw hf q)
    (hχ : PowerLaw χ (-gammaExp Δ E))
    (hup1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), m t ≤ hf t * χ t)
    (hup2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), m t ≤ hf t ^ (Δ / yh Δ - ε))
    (hlow : ∀ b : ℝ, 0 < b → b < min (nuExp E) (q / yh Δ) →
      PowerLawGE m (q - b * (3 - pExp Δ))) :
    PowerLaw m (wExp Δ E q) := by
  obtain ⟨hν, hy, hd⟩ := responses_exps Δ E hp hpE hE
  have hΔ : 0 < Δ := by unfold pExp at hp; linarith
  have hκ : 0 < Δ / yh Δ := div_pos hΔ hy
  refine ⟨?_, ?_⟩
  · unfold wExp
    apply responses_LE_max
    · have hmul := responses_LE_mul hh.1 hχ.1
        ((responses_GE_pos hh.2).mono fun _ h => h.le)
        ((responses_GE_pos hχ.2).mono fun _ h => h.le)
      rw [← sub_eq_add_neg] at hmul
      exact responses_LE_mono hup1 hmul
    · have hfam := responses_LE_rpow_family hq hκ hh hup2
      rwa [← mul_div_assoc] at hfam
  · intro ε hε
    have hμpos : 0 < min (nuExp E) (q / yh Δ) := lt_min hν (div_pos hq hy)
    have hw := responses_path_identity Δ E hp hpE hE q
    set μ := min (nuExp E) (q / yh Δ)
    have hd2 : 0 < 2 * (3 - pExp Δ) := by linarith
    have hηpos : 0 < min (μ / 2) (ε / (2 * (3 - pExp Δ))) :=
      lt_min (by linarith) (div_pos hε hd2)
    have hημ : min (μ / 2) (ε / (2 * (3 - pExp Δ))) ≤ μ / 2 := min_le_left _ _
    have hηε' : min (μ / 2) (ε / (2 * (3 - pExp Δ))) ≤ ε / (2 * (3 - pExp Δ)) :=
      min_le_right _ _
    set η := min (μ / 2) (ε / (2 * (3 - pExp Δ)))
    have hηε : η * (3 - pExp Δ) ≤ ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hηε' hd.le
      have hval : ε / (2 * (3 - pExp Δ)) * (3 - pExp Δ) = ε / 2 := by
        field_simp
      linarith
    have hb := hlow (μ - η) (by linarith) (by linarith)
    filter_upwards [hb (ε / 2) (by linarith), responses_ev_Ioo] with t h1 ht
    refine le_trans (responses_rpow_anti ht ?_) h1
    rw [← hw]
    nlinarith

end IsingThermal
