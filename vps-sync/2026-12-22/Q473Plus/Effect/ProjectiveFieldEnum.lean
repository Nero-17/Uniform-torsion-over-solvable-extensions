import Q473Plus.Effect.TargetFractions
import Q473Plus.Effect.ProjectiveDenCheck
import Q473Plus.Effect.ImageFraction
import Q473Plus.Effect.ProjectiveGenerates

namespace Q473Plus.Effect.Payload
open Atlas CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K I : Type} [Field K] [Fintype I] {n : ℕ}
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] (e : Fin n ≃ I) (j : live g)

theorem projective_field_generated :
    letI := baseField π
    IntermediateField.adjoin K (Set.range fun i => genericRatios g j (e i)) = ⊤ := by
  let _ := baseField π
  let _ : Nonempty (projectiveOpen g j) := j.property
  let _ := (baseRing π (projectiveOpen g j)).toAlgebra
  let B := imageRing π (projectiveOpen g j)
  have sub : B ≤ Algebra.adjoin K (Set.range fun i => genericRatios g j (e i)) := by
    have h := congrArg (Subalgebra.map (chartEmbedding π (projectiveOpen g j)))
      (projective_generates π g j)
    rw [AlgHom.map_adjoin, Algebra.map_top, ← Set.range_comp] at h
    refine h.ge.trans (Algebra.adjoin_mono ?_)
    rintro _ ⟨i,rfl⟩
    exact ⟨e.symm i.val, congrArg (genericRatios g j) (e.apply_symm_apply i.val)⟩
  have : IsFractionRing B X.functionField :=
    image_fraction π _ (projective_affine g π j)
  apply top_unique
  intro y _
  obtain ⟨⟨u,v⟩,eq⟩ := IsLocalization.surj (nonZeroDivisors B) y
  have nz : (v.val : X.functionField) ≠ 0 :=
    fun bad => (mem_nonZeroDivisors_iff_ne_zero.mp v.property) (Subtype.ext bad)
  exact IntermediateField.mem_adjoin_iff_div.mpr
    ⟨u,sub u.property,v.val,sub v.val.property,(eq_div_iff nz).mpr eq⟩

variable [Encodable K] [DecidableEq K] (E : List (Formula K (Fin n))) (ok : ValidJacobianInput E)

theorem projective_field_enum
    (rel : letI := (baseRing π (projectiveOpen g j)).toAlgebra
           relations (fun i => allRatio g (e i) j) E) :
    letI := baseField π
    Function.Surjective (targetFractionEnum (fun i => genericRatios g j (e i)) (erasedTest E ok)) ∧
    ∀ i, representsFraction (fun k => genericRatios g j (e k))
      (targetFractionCode (erasedTest E ok) i)
      (targetFractionEnum (fun k => genericRatios g j (e k)) (erasedTest E ok) i) := by
  let _ := baseField π
  let _ := (baseRing π (projectiveOpen g j)).toAlgebra
  have hz := idealTest_zero _ E ((affine_relations π g e j E).mpr rel) _ (erasedTest_correct E ok)
  exact ⟨targetFractionEnum_onto _ _ hz (projective_field_generated π g e j),
    targetFractionEnum_rep _ _ hz⟩

end Q473Plus.Effect.Payload
