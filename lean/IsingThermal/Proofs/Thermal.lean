-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingThermal.Defs.Exponents
public import IsingThermal.Proofs.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The thermal power laws from a response inequality

Given a positive nondecreasing differentiable `χ` on `(β₀, β_c)` with a coarse polynomial bound,
a unit `U_r = r^{3-p+o(1)}`, and a differential inequality `H' ≥ c U_r r^{p-E-λ} H^{1+κ}` for the
ratio `H = χ/U_r` at the frozen scale `r = t^{-ν+α}`, the ratio `H(β_c - t)` is smaller than every
fixed power `r^{c_*}`. Integrating the differential inequality over `[β_c - t, β_c - t/2]` would
otherwise contradict the size of the window. The upper bounds `χ(β_c - t) ≤ t^{-γ-ε}` and
`ξ(β_c - t) ≤ t^{-ν-ε}` follow, and together with the given lower bounds they give the two
logarithmic power laws.
-/

@[expose] public section

namespace IsingThermal

open Filter Topology Set

/-- For `a < 0` and any `M`, eventually `M < t^a` as `t ↓ 0`. -/
lemma thermal_ev_lt_rpow (a M : ℝ) (ha : a < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), M < t ^ a :=
  (tendsto_rpow_neg_nhdsGT_zero ha).eventually_gt_atTop M

/-- For `b > 0`, eventually `t ∈ (0, b)` as `t ↓ 0`. -/
lemma thermal_ev_mem_Ioo (b : ℝ) (hb : 0 < b) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 b :=
  Ioo_mem_nhdsGT hb

/-- `(t^a)^b = t^(a b)` for `t > 0`. -/
lemma thermal_rpow_rpow {t : ℝ} (ht : 0 < t) (a b : ℝ) : (t ^ a) ^ b = t ^ (a * b) :=
  (Real.rpow_mul ht.le a b).symm

/-- The coarse bound `χ ≤ B (β_c - β)^{-C'}` near `β_c` gives, for `0 < α < ν/2` and all small
`t`, the bound `χ ≤ (t^{-ν+α})^{2C'/ν + 1}` on the whole window `[β_c - t, β_c - t/2]`. -/
lemma thermal_coarse_window (χ : ℝ → ℝ) (βc B C' ν α : ℝ) (hC' : 0 < C') (hν : 0 < ν)
    (hα : 0 < α) (hαν : α < ν / 2)
    (hco : ∀ᶠ β in 𝓝[<] βc, χ β ≤ B * (βc - β) ^ (-C')) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ β' ∈ Icc (βc - t) (βc - t / 2),
      χ β' ≤ (t ^ (-ν + α)) ^ (2 * C' / ν + 1) := by
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hco
  have hl' : l < βc := hl
  filter_upwards [thermal_ev_mem_Ioo (min 1 (βc - l)) (lt_min one_pos (by linarith)),
    thermal_ev_lt_rpow (-ν / 2) (|B| * 2 ^ C') (by linarith)] with t ht hbig
  intro β' hβ'
  obtain ⟨ht0, ht1⟩ := ht
  have htl : t < βc - l := lt_of_lt_of_le ht1 (min_le_right _ _)
  have ht1' : t < 1 := lt_of_lt_of_le ht1 (min_le_left _ _)
  have hmem : β' ∈ Ioo l βc := ⟨by linarith [hβ'.1], by linarith [hβ'.2]⟩
  have hχ : χ β' ≤ B * (βc - β') ^ (-C') := hsub hmem
  have hd0 : 0 < t / 2 := by linarith
  have hdle : t / 2 ≤ βc - β' := by linarith [hβ'.2]
  have hpow : (βc - β') ^ (-C') ≤ (t / 2) ^ (-C') :=
    Real.rpow_le_rpow_of_nonpos hd0 hdle (by linarith)
  have hhalf : (t / 2) ^ (-C') = 2 ^ C' * t ^ (-C') := by
    rw [Real.div_rpow ht0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have hpos : 0 ≤ (βc - β') ^ (-C') := Real.rpow_nonneg (by linarith) _
  have hk : 0 < 2 * C' / ν + 1 := by positivity
  have hk2 : ν / 2 * (2 * C' / ν + 1) = C' + ν / 2 := by field_simp
  have hk3 : ν / 2 * (2 * C' / ν + 1) ≤ (ν - α) * (2 * C' / ν + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hk.le
  have hk4 : (-ν + α) * (2 * C' / ν + 1) = -((ν - α) * (2 * C' / ν + 1)) := by ring
  calc χ β' ≤ B * (βc - β') ^ (-C') := hχ
    _ ≤ |B| * (βc - β') ^ (-C') := mul_le_mul_of_nonneg_right (le_abs_self B) hpos
    _ ≤ |B| * (2 ^ C' * t ^ (-C')) := by
        rw [← hhalf]; exact mul_le_mul_of_nonneg_left hpow (abs_nonneg B)
    _ = (|B| * 2 ^ C') * t ^ (-C') := by ring
    _ ≤ t ^ (-ν / 2) * t ^ (-C') :=
        mul_le_mul_of_nonneg_right hbig.le (Real.rpow_nonneg ht0.le _)
    _ = t ^ (-ν / 2 + -C') := (Real.rpow_add ht0 _ _).symm
    _ ≤ t ^ ((-ν + α) * (2 * C' / ν + 1)) := by
        apply Real.rpow_le_rpow_of_exponent_ge ht0 ht1'.le
        linarith
    _ = (t ^ (-ν + α)) ^ (2 * C' / ν + 1) := (thermal_rpow_rpow ht0 _ _).symm

/-- The ratio `H = χ(β_c - t)/U_r` at the frozen scale `r = t^{-ν+α}` is eventually below any
fixed power `r^{c_*}`, for a suitable `α ∈ (0, ν/2)`: otherwise the differential inequality,
integrated over `[β_c - t, β_c - t/2]`, forces `t r^{1/ν - λ - δ} ≲ r^{-c_* κ}`, which fails for
small `t` once the losses `α/(ν(ν-α)) + λ + δ` are below `c_* κ`. -/
theorem thermal_small_ratio (p E ν : ℝ) (hν : ν = 1 / (3 - E)) (hp : 1 < p) (hpE : p < E)
    (hE : E < 3) (β₀ βc : ℝ) (hβ : β₀ < βc) (χ χ' U : ℝ → ℝ)
    (hχpos : ∀ β ∈ Ioo β₀ βc, 0 < χ β)
    (hderiv : ∀ β ∈ Ioo β₀ βc, HasDerivAt χ (χ' β) β)
    (hmono : ∀ β ∈ Ioo β₀ βc, 0 ≤ χ' β)
    (hU : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in atTop,
      r ^ (3 - p - δ) ≤ U r ∧ U r ≤ r ^ (3 - p + δ))
    (hcoarse : ∃ B C' : ℝ, 0 < C' ∧ ∀ᶠ β in 𝓝[<] βc, χ β ≤ B * (βc - β) ^ (-C'))
    (hresp : ∀ cs Cs : ℝ, 0 < cs → 0 < Cs → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 < α → α < ν / 2 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ β' ∈ Icc (βc - t) (βc - t / 2),
          (t ^ (-ν + α)) ^ cs ≤ χ β' / U (t ^ (-ν + α)) →
          χ β' ≤ (t ^ (-ν + α)) ^ Cs →
          c * U (t ^ (-ν + α)) *
              (t ^ (-ν + α)) ^ (p - E - (3 + 3 * (3 - 2 * p)) * η) *
              (χ β' / U (t ^ (-ν + α))) ^
                (2 - (3 - 2 * p) / (3 - p) - η) ≤
            χ' β' / U (t ^ (-ν + α)))
    (cs : ℝ) (hcs : 0 < cs) :
    ∃ α : ℝ, 0 < α ∧ α < ν / 2 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      χ (βc - t) / U (t ^ (-ν + α)) < (t ^ (-ν + α)) ^ cs := by
  have h3E : 0 < 3 - E := by linarith
  have hνpos : 0 < ν := by rw [hν]; positivity
  have hν3E : ν * (3 - E) = 1 := by rw [hν]; field_simp
  have h3p : 0 < 3 - p := by linarith
  have ha₀ : (3 - 2 * p) / (3 - p) < 1 / 2 := by rw [div_lt_iff₀ h3p]; linarith
  -- monotonicity of `χ` on `(β₀, β_c)`
  have hmonoOn : MonotoneOn χ (Ioo β₀ βc) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo β₀ βc) (f' := χ')
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx ⊢
      exact (hderiv x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact hmono x hx
  -- the parameters
  obtain ⟨B, C', hC', hco⟩ := hcoarse
  have hCspos : 0 < 2 * C' / ν + 1 := by positivity
  obtain ⟨η₀, hη₀, hη⟩ := hresp cs (2 * C' / ν + 1) hcs hCspos
  set L := |3 + 3 * (3 - 2 * p)| + 1 with hL
  have hLpos : 0 < L := by positivity
  set η := min (η₀ / 2) (min (1 / 8) (cs / (16 * L))) with hηdef
  have hηpos : 0 < η := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  have hηη₀ : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη8 : η ≤ 1 / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hηL : η ≤ cs / (16 * L) := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨c, hc, hresp'⟩ := hη η hηpos hηη₀
  set κ := 1 - (3 - 2 * p) / (3 - p) - η with hκ
  have hκ4 : 1 / 4 < κ := by linarith
  have hκpos : 0 < κ := by linarith
  set lam := (3 + 3 * (3 - 2 * p)) * η with hlam
  have hlam16 : lam ≤ cs / 16 := by
    have h1 : lam ≤ |3 + 3 * (3 - 2 * p)| * η :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hηpos.le
    have h2 : |3 + 3 * (3 - 2 * p)| * η ≤ L * η :=
      mul_le_mul_of_nonneg_right (by linarith) hηpos.le
    have h3 : L * η ≤ L * (cs / (16 * L)) := mul_le_mul_of_nonneg_left hηL hLpos.le
    have h4 : L * (cs / (16 * L)) = cs / 16 := by field_simp
    linarith
  set δ := cs / 16 with hδ
  have hδpos : 0 < δ := by positivity
  set α := min (ν / 4) (cs * ν ^ 2 / 32) with hαdef
  have hαpos : 0 < α := lt_min (by positivity) (by positivity)
  have hαν4 : α ≤ ν / 4 := min_le_left _ _
  have hαcs : α ≤ cs * ν ^ 2 / 32 := min_le_right _ _
  have hαν2 : α < ν / 2 := by linarith
  -- the exponent of the contradiction is negative
  set e2 := (-ν + α) * (3 - E - δ - lam + cs * κ) + 1 with he2
  have he2neg : e2 < 0 := by
    have hX : cs / 8 < cs * κ - δ - lam := by
      have : cs * (1 / 4) < cs * κ := mul_lt_mul_of_pos_left hκ4 hcs
      linarith
    have i1 : α * (3 - E) ≤ cs * ν ^ 2 / 32 * (3 - E) := mul_le_mul_of_nonneg_right hαcs h3E.le
    have i2 : cs * ν ^ 2 / 32 * (3 - E) = cs * ν / 32 := by
      rw [show cs * ν ^ 2 / 32 * (3 - E) = cs * ν / 32 * (ν * (3 - E)) by ring, hν3E, mul_one]
    have i3 : 3 * ν / 4 * (cs * κ - δ - lam) ≤ (ν - α) * (cs * κ - δ - lam) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have i4 : 3 * ν / 4 * (cs / 8) < 3 * ν / 4 * (cs * κ - δ - lam) :=
      mul_lt_mul_of_pos_left hX (by positivity)
    have i5 : e2 = α * (3 - E) - (ν - α) * (cs * κ - δ - lam) + (1 - ν * (3 - E)) := by
      rw [he2]; ring
    have i6 : 0 < cs * ν := mul_pos hcs hνpos
    nlinarith
  refine ⟨α, hαpos, hαν2, ?_⟩
  have hrtend : Tendsto (fun t : ℝ => t ^ (-ν + α)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have hκc : 0 < κ * c := mul_pos hκpos hc
  filter_upwards [hresp' α hαpos hαν2, hrtend.eventually (hU δ hδpos),
    thermal_coarse_window χ βc B C' ν α hC' hνpos hαpos hαν2 hco,
    thermal_ev_mem_Ioo (βc - β₀) (by linarith),
    thermal_ev_lt_rpow e2 (2 / (κ * c)) he2neg] with t hR hUt hCo ht hbig
  obtain ⟨ht0, htβ⟩ := ht
  set r := t ^ (-ν + α) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos ht0 _
  have hUpos : 0 < U r := lt_of_lt_of_le (Real.rpow_pos_of_pos hrpos _) hUt.1
  by_contra hcon0
  have hcon := not_lt.mp hcon0
  -- the window `[β_c - t, β_c - t/2]` lies in `(β₀, β_c)`
  have hwin : ∀ x ∈ Icc (βc - t) (βc - t / 2), x ∈ Ioo β₀ βc := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hleft : βc - t ∈ Icc (βc - t) (βc - t / 2) := ⟨le_rfl, by linarith⟩
  have hHge : ∀ x ∈ Icc (βc - t) (βc - t / 2), r ^ cs ≤ χ x / U r := fun x hx =>
    le_trans hcon
      (div_le_div_of_nonneg_right (hmonoOn (hwin _ hleft) (hwin x hx) hx.1) hUpos.le)
  -- integrate the differential inequality over the window
  set K := c * U r * r ^ (p - E - lam) with hK
  have heq : βc - t + t / 2 = βc - t / 2 := by ring
  have hcont : ContinuousOn (fun x => χ x / U r) (Icc (βc - t) (βc - t + t / 2)) := by
    rw [heq]
    intro x hx
    exact ((hderiv x (hwin x hx)).continuousAt.div_const _).continuousWithinAt
  have hderH : ∀ x ∈ Ioo (βc - t) (βc - t + t / 2),
      HasDerivAt (fun x => χ x / U r) (χ' x / U r) x := by
    rw [heq]
    intro x hx
    exact (hderiv x (hwin x (Ioo_subset_Icc_self hx))).div_const _
  have hposH : ∀ x ∈ Icc (βc - t) (βc - t + t / 2), 0 < χ x / U r := by
    rw [heq]
    intro x hx
    exact div_pos (hχpos x (hwin x hx)) hUpos
  have hlowH : ∀ x ∈ Ioo (βc - t) (βc - t + t / 2),
      K * (χ x / U r) ^ (1 + κ) ≤ χ' x / U r := by
    rw [heq]
    intro x hx
    have hxI := Ioo_subset_Icc_self hx
    have h := hR x hxI (hHge x hxI) (hCo x hxI)
    have hexp : 2 - (3 - 2 * p) / (3 - p) - η = 1 + κ := by rw [hκ]; ring
    rw [hexp] at h
    exact h
  have hode := sec9_ode_integration_proof (fun x => χ x / U r) (fun x => χ' x / U r)
    (βc - t) (t / 2) K κ (by linarith) hκpos hcont hderH hposH hlowH
  -- compare the two sides
  have hRHS : (χ (βc - t) / U r) ^ (-κ) ≤ (r ^ cs) ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hrpos _) hcon (by linarith)
  have hKlow : c * r ^ (3 - p - δ) * r ^ (p - E - lam) ≤ K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUt.1 hc.le)
      (Real.rpow_nonneg hrpos.le _)
  have hLK : κ * (c * r ^ (3 - p - δ) * r ^ (p - E - lam)) * (t / 2) ≤ κ * K * (t / 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKlow hκpos.le) (by linarith)
  have hL1 : r ^ (3 - p - δ) * r ^ (p - E - lam) * t =
      t ^ ((-ν + α) * (3 - p - δ) + (-ν + α) * (p - E - lam) + 1) := by
    rw [Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_one, hr, thermal_rpow_rpow ht0,
      thermal_rpow_rpow ht0]
  have hR1 : t ^ e2 * (r ^ cs) ^ (-κ) = t ^ (e2 + (-ν + α) * cs * (-κ)) := by
    rw [Real.rpow_add ht0 e2 ((-ν + α) * cs * (-κ)), hr, thermal_rpow_rpow ht0,
      thermal_rpow_rpow ht0]
  have hexp2 : (-ν + α) * (3 - p - δ) + (-ν + α) * (p - E - lam) + 1 =
      e2 + (-ν + α) * cs * (-κ) := by
    rw [he2]; ring
  have hA : r ^ (3 - p - δ) * r ^ (p - E - lam) * t = t ^ e2 * (r ^ cs) ^ (-κ) := by
    rw [hL1, hR1, hexp2]
  have hQpos : 0 < (r ^ cs) ^ (-κ) := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hrpos _) _
  have hgt : 1 < κ * c / 2 * t ^ e2 := by
    rw [div_lt_iff₀ hκc] at hbig
    have : κ * c / 2 * t ^ e2 = t ^ e2 * (κ * c) / 2 := by ring
    linarith
  have hfin : κ * c / 2 * t ^ e2 * (r ^ cs) ^ (-κ) ≤ (r ^ cs) ^ (-κ) := by
    calc κ * c / 2 * t ^ e2 * (r ^ cs) ^ (-κ)
        = κ * (c * r ^ (3 - p - δ) * r ^ (p - E - lam)) * (t / 2) := by
          rw [mul_assoc (κ * c / 2), ← hA]; ring
      _ ≤ κ * K * (t / 2) := hLK
      _ ≤ (χ (βc - t) / U r) ^ (-κ) := hode
      _ ≤ (r ^ cs) ^ (-κ) := hRHS
  have := lt_mul_of_one_lt_left hQpos hgt
  linarith

/-- The thermal laws `ξ(β_c - t) = t^{-ν+o(1)}` and `χ(β_c - t) = t^{-γ+o(1)}` from the
response inequality, the unit asymptotics, the coarse bound, the tail bound and the two lower
bounds. -/
theorem thm_1_1_thermal_laws_proof (Δ E : ℝ) (hp : 1 < pExp Δ) (hpE : pExp Δ < E) (hE : E < 3)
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
    PowerLaw (fun t => ξ (βc - t)) (-nuExp E) ∧ PowerLaw (fun t => χ (βc - t)) (-gammaExp Δ E) := by
  have h3E : 0 < 3 - E := by linarith
  have hνpos : 0 < nuExp E := by unfold nuExp; positivity
  have hstep := thermal_small_ratio (pExp Δ) E (nuExp E) rfl hp hpE hE β₀ βc hβ χ χ' U hχpos
    hderiv hmono hU hcoarse hresp
  refine ⟨⟨?_, hξlow⟩, ⟨?_, hχlow⟩⟩
  · -- the upper bound for `ξ`
    intro ε hε
    obtain ⟨C, hC⟩ := htail
    set ν := nuExp E with hνdef
    have hcs : 0 < ε / (2 * ν) := by positivity
    have hνcs : ν * (ε / (2 * ν)) = ε / 2 := by field_simp
    obtain ⟨α, hα, hαν, hsmall⟩ := hstep (ε / (2 * ν)) hcs
    filter_upwards [hC α hα hαν, hsmall, thermal_ev_mem_Ioo 1 one_pos,
      thermal_ev_lt_rpow (-(ε / 2)) |C| (by linarith)] with t hξ hH ht hCt
    obtain ⟨ht0, ht1⟩ := ht
    show ξ (βc - t) ≤ t ^ (-ν - ε)
    set cs := ε / (2 * ν) with hcsdef
    set r := t ^ (-ν + α) with hr
    have hr1 : 1 ≤ r :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1.le (by linarith)
    have hrcs : 1 ≤ r ^ cs := Real.one_le_rpow hr1 hcs.le
    have hmax : max 1 (χ (βc - t) / U r) ≤ r ^ cs := max_le hrcs hH.le
    have hrnn : 0 ≤ r := by linarith
    have hm0 : 0 ≤ max 1 (χ (βc - t) / U r) := le_trans zero_le_one (le_max_left _ _)
    have hrr : r * r ^ cs = t ^ ((-ν + α) + (-ν + α) * cs) := by
      rw [Real.rpow_add ht0, hr, thermal_rpow_rpow ht0]
    have hexp : -ν - ε / 2 ≤ (-ν + α) + (-ν + α) * cs := by
      have : 0 ≤ α * cs := mul_nonneg hα.le hcs.le
      nlinarith
    calc ξ (βc - t) ≤ C * r * max 1 (χ (βc - t) / U r) := hξ
      _ ≤ |C| * r * max 1 (χ (βc - t) / U r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hrnn) hm0
      _ ≤ |C| * r * r ^ cs :=
          mul_le_mul_of_nonneg_left hmax (mul_nonneg (abs_nonneg C) hrnn)
      _ = |C| * t ^ ((-ν + α) + (-ν + α) * cs) := by rw [mul_assoc, hrr]
      _ ≤ |C| * t ^ (-ν - ε / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hexp)
            (abs_nonneg C)
      _ ≤ t ^ (-(ε / 2)) * t ^ (-ν - ε / 2) :=
          mul_le_mul_of_nonneg_right hCt.le (Real.rpow_nonneg ht0.le _)
      _ = t ^ (-ν - ε) := by rw [← Real.rpow_add ht0]; ring_nf
  · -- the upper bound for `χ`
    intro ε hε
    set ν := nuExp E with hνdef
    set p := pExp Δ with hpdef
    have hcs : 0 < ε / (2 * ν) := by positivity
    have hνcs : ν * (ε / (2 * ν)) = ε / 2 := by field_simp
    obtain ⟨α, hα, hαν, hsmall⟩ := hstep (ε / (2 * ν)) hcs
    have hrtend : Tendsto (fun t : ℝ => t ^ (-ν + α)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith)
    filter_upwards [hsmall, hrtend.eventually (hU (ε / (2 * ν)) hcs),
      thermal_ev_mem_Ioo 1 one_pos] with t hH hUt ht
    obtain ⟨ht0, ht1⟩ := ht
    show χ (βc - t) ≤ t ^ (-((3 - p) * ν) - ε)
    set cs := ε / (2 * ν) with hcsdef
    set r := t ^ (-ν + α) with hr
    have hrpos : 0 < r := Real.rpow_pos_of_pos ht0 _
    have hUpos : 0 < U r := lt_of_lt_of_le (Real.rpow_pos_of_pos hrpos _) hUt.1
    have hrr : r ^ cs * r ^ (3 - p + cs) = t ^ ((-ν + α) * cs + (-ν + α) * (3 - p + cs)) := by
      rw [Real.rpow_add ht0, hr, thermal_rpow_rpow ht0, thermal_rpow_rpow ht0]
    have hexp : -((3 - p) * ν) - ε ≤ (-ν + α) * cs + (-ν + α) * (3 - p + cs) := by
      have h1 : 0 ≤ α * (3 - p + 2 * cs) := mul_nonneg hα.le (by linarith)
      have h2 : (-ν + α) * cs + (-ν + α) * (3 - p + cs) =
          -((3 - p) * ν) - 2 * (ν * cs) + α * (3 - p + 2 * cs) := by ring
      linarith
    calc χ (βc - t) = χ (βc - t) / U r * U r := (div_mul_cancel₀ _ hUpos.ne').symm
      _ ≤ r ^ cs * U r := mul_le_mul_of_nonneg_right hH.le hUpos.le
      _ ≤ r ^ cs * r ^ (3 - p + cs) :=
          mul_le_mul_of_nonneg_left hUt.2 (Real.rpow_nonneg hrpos.le _)
      _ = t ^ ((-ν + α) * cs + (-ν + α) * (3 - p + cs)) := hrr
      _ ≤ t ^ (-((3 - p) * ν) - ε) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hexp

end IsingThermal
