import Mathlib

namespace Q473.Fields

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- The finite Galois subextensions fixed by a normal subgroup detect its closure
in the Krull topology. -/
theorem topologicalClosure_eq_iInf_fixingSubgroup
    (H : Subgroup (Ω ≃ₐ[K] Ω)) [H.Normal] :
    H.topologicalClosure = ⨅ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (_ : H ≤ L.fixingSubgroup), L.fixingSubgroup := by
  apply le_antisymm
  · refine le_iInf fun L => le_iInf fun _ => le_iInf fun _ => le_iInf fun hL => ?_
    exact H.topologicalClosure_minimal hL (InfiniteGalois.fixingSubgroup_isClosed L)
  · let C : ClosedSubgroup (Ω ≃ₐ[K] Ω) :=
      ⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩
    have hC : (IntermediateField.fixedField H.topologicalClosure).fixingSubgroup =
        H.topologicalClosure := InfiniteGalois.fixingSubgroup_fixedField C
    have : H.topologicalClosure.Normal := H.is_normal_topologicalClosure
    intro σ hσ
    rw [← hC]
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    let L := FiniteGaloisIntermediateField.adjoin K ({x} : Set Ω)
    have hL : L.toIntermediateField ≤ IntermediateField.fixedField H.topologicalClosure := by
      unfold L
      rw [FiniteGaloisIntermediateField.adjoin_val,
        IntermediateField.normalClosure_le_iff_of_normal, IntermediateField.adjoin_le_iff]
      exact Set.singleton_subset_iff.mpr hx
    have hH : H ≤ L.toIntermediateField.fixingSubgroup :=
      H.le_topologicalClosure.trans
        ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp hL)
    simp only [Subgroup.mem_iInf] at hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp
      (hσ L.toIntermediateField L.finiteDimensional L.isGalois hH) x
        (FiniteGaloisIntermediateField.subset_adjoin K {x} (Set.mem_singleton x))

end Q473.Fields
