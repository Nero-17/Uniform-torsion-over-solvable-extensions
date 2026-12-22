import Mathlib
namespace Q473Plus.Dominance
open CategoryTheory AlgebraicGeometry
variable {X S : Scheme} (f : X ⟶ S) (η : S)
theorem irreducible_of_generic (hg : IsGenericPoint η (Set.univ : Set S))
    (ho : IsOpenMap f) [IrreducibleSpace (f.fiber η)] : IrreducibleSpace X := by
  have hη : IsIrreducible (f ⁻¹' {η}) := by
    rw [← f.range_fiberι, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (f.fiberι η).continuous.continuousOn
  have ht := hg.isIrreducible.isPreirreducible.preimage_of_dense_isPreirreducible_fiber f ho
  have h : IsPreirreducible (f ⁻¹' Set.univ) := by
    apply ht
    exact hg.def.symm.le.trans (closure_mono (Set.singleton_subset_iff.mpr
      ⟨Set.mem_univ _, hη.isPreirreducible⟩))
  rw [Set.preimage_univ] at h
  exact (irreducibleSpace_def _).mpr ⟨hη.nonempty.mono (Set.subset_univ _), h⟩

theorem integral_of_generic [Flat f] [LocallyOfFinitePresentation f] [IsReduced X]
    (hg : IsGenericPoint η (Set.univ : Set S)) [IrreducibleSpace (f.fiber η)] :
    IsIntegral X :=
  (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨irreducible_of_generic f η hg f.isOpenMap, inferInstance⟩

#print axioms irreducible_of_generic
#print axioms integral_of_generic
end Q473Plus.Dominance
