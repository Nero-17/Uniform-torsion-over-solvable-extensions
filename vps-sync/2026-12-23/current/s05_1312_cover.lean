import Mathlib

namespace Q473.Cover1312

/-- The discrete translation action supplies disjoint translates of a
neighbourhood of zero, transported to each point of the ambient space. -/
theorem quotient_cover {V : Type*} [NormedAddCommGroup V]
    (Λ : AddSubgroup V) [DiscreteTopology Λ] :
    IsCoveringMap ((↑) : V → V ⧸ Λ) ∧
      ((↑) : V → V ⧸ Λ) ⁻¹' ({0} : Set (V ⧸ Λ)) = (Λ : Set V) := by
  have h : IsAddQuotientCoveringMap ((↑) : V → V ⧸ Λ) Λ :=
    AddSubgroup.isAddQuotientCoveringMap_of_comm Λ DiscreteTopology.isDiscrete
  refine ⟨h.isCoveringMap, ?_⟩
  ext x
  exact QuotientAddGroup.eq_zero_iff x

end Q473.Cover1312
