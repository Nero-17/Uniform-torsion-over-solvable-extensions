import Mathlib

namespace Q473Plus.Effect.Degree

variable {I J K : Type} [Field K]

theorem productCoordinates_adjoin (k : Type) [Field k] [Algebra k K] (y : I → J → K) :
    (⨆ i, IntermediateField.adjoin k (Set.range (y i))) =
      IntermediateField.adjoin k (Set.range fun p : I × J => y p.1 p.2) := by
  apply le_antisymm
  · refine iSup_le fun i => IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨(i, j), rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact (le_iSup (fun i => IntermediateField.adjoin k (Set.range (y i))) i)
      (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)

theorem iSup_nonconstant {k : Type} [Field k] [Algebra k K]
    (F : I → IntermediateField k K) :
    (⨆ i : {i // F i ≠ ⊥}, F i.val) = ⨆ i, F i := by
  refine le_antisymm (iSup_le fun i => le_iSup F i.val) (iSup_le fun i => ?_)
  by_cases hi : F i = ⊥
  · rw [hi]
    exact bot_le
  · exact le_iSup (fun j : {j // F j ≠ ⊥} => F j.val) ⟨i, hi⟩

end Q473Plus.Effect.Degree

