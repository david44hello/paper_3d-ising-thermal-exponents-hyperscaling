-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic

/-!
# The exponents of the theorem and logarithmic power laws

Notation of Section 1 of the paper. `Δ` is the spin dimension and `E` the first positive spin-even
dimension of the critical limit.

* `pExp Δ = 2Δ` (the exponent `p`),
* `yh Δ = 3 - Δ` (the magnetic scaling dimension `y_h`),
* `nuExp E = 1 / (3 - E)` (the correlation-length exponent `ν`),
* `gammaExp Δ E = (3 - p) ν` (the susceptibility exponent `γ`),
* `respExp Δ E j = ν (2 j y_h - 3)` (the exponent of the `2j`-th magnetic response),
* `wExp Δ E q = max {q - γ, q Δ / y_h}` (the magnetization exponent along `h = t^q`).

All exponent statements of the paper are logarithmic. `PowerLaw f e` says `f t = t^(e + o(1))`
as `t ↓ 0`: for every `ε > 0`, eventually `t^(e + ε) ≤ f t ≤ t^(e - ε)`. The one-sided forms
`PowerLawLE f e` (`f t ≤ t^(e + o(1))`) and `PowerLawGE f e` (`f t ≥ t^(e + o(1))`) are the two
halves.
-/

@[expose] public section

namespace IsingThermal

open Filter Topology

/-- `p = 2Δ`. -/
noncomputable def pExp (Δ : ℝ) : ℝ := 2 * Δ

/-- `y_h = 3 - Δ`. -/
noncomputable def yh (Δ : ℝ) : ℝ := 3 - Δ

/-- `ν = 1 / (3 - E)`. -/
noncomputable def nuExp (E : ℝ) : ℝ := 1 / (3 - E)

/-- `γ = (3 - p) ν`. -/
noncomputable def gammaExp (Δ E : ℝ) : ℝ := (3 - pExp Δ) * nuExp E

/-- `ν (2 j y_h - 3)`, the exponent of `(-1)^(j-1) ∂_h^{2j} P(β, 0)` as a power of `1/t`. -/
noncomputable def respExp (Δ E : ℝ) (j : ℕ) : ℝ := nuExp E * (2 * j * yh Δ - 3)

/-- `w(q) = max {q - γ, q Δ / y_h}`. -/
noncomputable def wExp (Δ E q : ℝ) : ℝ := max (q - gammaExp Δ E) (q * Δ / yh Δ)

/-- `f t ≤ t^(e + o(1))` as `t ↓ 0`. -/
def PowerLawLE (f : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ t ^ (e - ε)

/-- `f t ≥ t^(e + o(1))` as `t ↓ 0`. -/
def PowerLawGE (f : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (e + ε) ≤ f t

/-- `f t = t^(e + o(1))` as `t ↓ 0`. -/
def PowerLaw (f : ℝ → ℝ) (e : ℝ) : Prop :=
  PowerLawLE f e ∧ PowerLawGE f e

end IsingThermal
