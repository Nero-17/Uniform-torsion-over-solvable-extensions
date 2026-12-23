import Mathlib

namespace Q473.CE74.BasisNormalHull

theorem finite_galois_hull {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [IsAlgClosure K Ω] (E : IntermediateField K Ω)
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ L : IntermediateField K Ω, E ≤ L ∧ FiniteDimensional K L ∧ IsGalois K L ∧
      L.fixingSubgroup ≤ E.fixingSubgroup ∧
      ∀ σ ∈ L.fixingSubgroup, ∀ x ∈ E, σ x = x := by
  let L := IntermediateField.normalClosure K E Ω
  have h : E ≤ L := IntermediateField.le_normalClosure E
  have fix : L.fixingSubgroup ≤ E.fixingSubgroup := IntermediateField.fixingSubgroup_le h
  refine ⟨L, h, normalClosure.is_finiteDimensional K E Ω,
    IsGalois.normalClosure_of_isSeparable K E Ω, fix, ?_⟩
  intro σ hσ
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (fix hσ)

end Q473.CE74.BasisNormalHull
