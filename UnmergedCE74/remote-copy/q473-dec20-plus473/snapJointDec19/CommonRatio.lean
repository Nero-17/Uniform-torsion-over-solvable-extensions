import CommonProjective
import Q473Plus.Effect.BigNegativeTuple
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules)
theorem ratio_of_coordinates {d m : ℕ}
    (tr : letI := baseField π
          Algebra.trdeg K X.functionField = d)
    (z : Fin d → X.functionField)
    (ind : letI := baseField π
           AlgebraicIndependent K z)
    (rat : ∀ i, z i ∈ allSectionRatios (linePower D (m+1))) :
    ratioDimension π D = d := by
  letI := baseField π
  let F := fun i : ℕ => IntermediateField.adjoin K (allSectionRatios (linePower D (i+1)))
  change (⨆ i, Algebra.trdeg K (F i)) = d
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · exact (trdeg_le_of_injective (F i).val (F i).val.injective).trans_eq tr
  · let v : Fin d → F m := fun i => ⟨z i,IntermediateField.subset_adjoin K _ (rat i)⟩
    have hv : AlgebraicIndependent K v := AlgebraicIndependent.of_comp (F m).val ind
    have bd : (d : Cardinal) ≤ Algebra.trdeg K (F m) := by
      simpa using hv.cardinalMk_le_trdeg
    exact bd.trans (le_ciSup (f := fun i => Algebra.trdeg K (F i)) Cardinal.bddAbove_of_small m)
#print axioms ratio_of_coordinates
end Q473Plus.Effect.Payload
