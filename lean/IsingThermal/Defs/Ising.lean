-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset

/-!
# The finite-volume Ising partition function

`logPartition G β h = log Z_Λ(β, h)` for the Ising model on a finite simple graph `G` with vertex
set `Λ`, coupling `β` on every edge and field `h` at every vertex, with the fair-sign reference
measure (the factor `2^{-|Λ|}`):
`Z_Λ(β, h) = 2^{-|Λ|} ∑_σ exp(β ∑_{uv ∈ E} σ_u σ_v + h ∑_v σ_v)`.
A spin configuration `σ : Λ → {±1}` is encoded by its set `A` of minus spins: `σ_v = -1` iff
`v ∈ A`, and `σ_u σ_v = -1` iff the edge `uv` has exactly one end in `A`.
-/

@[expose] public section

namespace IsingThermal

/-- `log Z_Λ(β, h)` with the fair-sign reference measure. -/
noncomputable def logPartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (β h : ℝ) : ℝ :=
  Real.log ((2 : ℝ)⁻¹ ^ Fintype.card V * ∑ A ∈ (Finset.univ : Finset V).powerset,
    Real.exp (β * ∑ e ∈ G.edgeFinset,
        (if ¬ (e.toFinset ⊆ A) ∧ ¬ (e.toFinset ⊆ Aᶜ) then (-1 : ℝ) else 1)
      + h * ∑ v, (if v ∈ A then (-1 : ℝ) else 1)))

end IsingThermal
