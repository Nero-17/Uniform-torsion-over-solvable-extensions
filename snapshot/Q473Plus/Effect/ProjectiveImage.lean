import Q473Plus.Effect.ProjectiveGenerates
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K : Type} [Fintype I] [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

theorem projective_image (j : live g) :
    letI := baseField π
    letI : Nonempty (projectiveOpen g j) := j.property
    imageRing π (projectiveOpen g j) = Algebra.adjoin K (Set.range fun i : live g =>
      (pivots g j : X.functionField) / (pivots g i : X.functionField)) := by
  letI := baseField π
  letI : Nonempty (projectiveOpen g j) := j.property
  letI := (baseRing π (projectiveOpen g j)).toAlgebra
  have h := congrArg (Subalgebra.map (chartEmbedding π (projectiveOpen g j)))
    (projective_generates π g j)
  rw [AlgHom.map_adjoin,Algebra.map_top,← Set.range_comp] at h
  refine h.symm.trans ?_
  congr 2
  funext i
  exact projective_ratios g i j
end
end Q473Plus.Effect.Payload
