import CommonSourceIso
import AtlasDimensionDomain
import Q473Plus.Effect.RechartBase

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem targetPatchImmersion {X : Scheme.{0}} [IsIntegral X] {b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)]
    (E : Fin b → List (Formula ℂ (Fin b)))
    (patch : allPatchRelations π g (Equiv.refl _) E) (j : live g) :
    ∃ k : Spec (CommRingCat.of (affineEquations (E j.val))) ⟶ X,
      IsOpenImmersion k ∧ k ≫ π =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineEquations (E j.val)))) := by
  let U := projectiveOpen g j
  haveI : Nonempty U := j.property
  letI := (baseRing π U).toAlgebra
  have au : IsAffineOpen U := projective_affine g π j
  have span : Algebra.adjoin ℂ (Set.range (fun l => allRatio g l j)) = ⊤ :=
    all_chart_generates π g (Equiv.refl _) j.val
  obtain ⟨e⟩ := sourceEquationIso (E j.val) (fun l => allRatio g l j) span (patch j.val)
  exact ⟨rechart au e.symm.toRingEquiv, inferInstance,
    rechart_base au e.symm.toRingEquiv π e.symm.commutes⟩

#print axioms targetPatchImmersion
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
