import Mathlib

namespace Q473.CE74.BasisCoeffField

theorem finite_coefficients (K : Type*) {Ω I : Type*}
    [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    [Finite I] (S : I → Set Ω) (hS : ∀ i, (S i).Finite) :
    FiniteDimensional K (IntermediateField.adjoin K (⋃ i, S i)) ∧
    ∀ i, S i ⊆ (IntermediateField.adjoin K (⋃ j, S j) : Set Ω) := by
  classical
  have h : (⋃ i, S i).Finite := Set.finite_iUnion hS
  letI := h.fintype
  constructor
  · exact IntermediateField.finiteDimensional_adjoin (S := ⋃ i, S i)
      fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  · intro i x hx
    exact IntermediateField.subset_adjoin K _ (Set.mem_iUnion.mpr ⟨i, hx⟩)

end Q473.CE74.BasisCoeffField
