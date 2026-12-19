import Mathlib

/-! Each inclusion in the lattice sandwich has a separate role. -/

namespace Q473.PolarBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subgroup whose multiples lie in a discrete lattice is discrete. -/
theorem sandwich_discrete [FiniteDimensional ℝ E] (O M : Submodule ℤ E)
    [DiscreteTopology O] {p : ℕ} (hp : 0 < p) (hMO : ∀ x ∈ M, p • x ∈ O) :
    DiscreteTopology M := by
  let e := (LinearEquiv.smulOfNeZero ℝ E (p : ℝ) (by positivity)).toContinuousLinearEquiv
  have hd : DiscreteTopology (e ⁻¹' (O : Set E)) :=
    DiscreteTopology.preimage_of_continuous_injective (O : Set E) e.continuous e.injective
  refine DiscreteTopology.of_subset (t := (M : Set E)) hd ?_
  intro x hx
  change (p : ℝ) • x ∈ O
  rw [Nat.cast_smul_eq_nsmul]
  exact hMO x hx

/-- Containing the positive integer multiples of a full lattice gives full real span. -/
theorem sandwich_isZLattice (O M : Submodule ℤ E) [DiscreteTopology O]
    [IsZLattice ℝ O] [DiscreteTopology M] {p : ℕ} (hp : 0 < p)
    (hOM : ∀ x ∈ O, p • x ∈ M) : IsZLattice ℝ M := by
  refine ⟨top_unique ?_⟩
  rw [← (inferInstance : IsZLattice ℝ O).span_top]
  apply Submodule.span_le.mpr
  intro x hx
  have h : (p : ℝ) • x ∈ Submodule.span ℝ (M : Set E) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Submodule.subset_span (hOM x hx)
  have hp' : (p : ℝ) ≠ 0 := by positivity
  change x ∈ Submodule.span ℝ (M : Set E)
  have hx' := (Submodule.span ℝ (M : Set E)).smul_mem (p : ℝ)⁻¹ h
  rw [inv_smul_smul₀ hp'] at hx'
  exact hx'

end Q473.PolarBridge
