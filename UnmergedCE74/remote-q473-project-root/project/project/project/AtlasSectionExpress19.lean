import Q473Plus.Effect.AllChartGenerates
import Q473Plus.Effect.AllRatio
import Q473Plus.Effect.AffineEdge

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas MvPolynomial

set_option maxHeartbeats 1800000 in
theorem sectionExpress19 {L : Type} [Field L] {b : ℕ} {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] (i : live g)
    (w : Γ(X,projectiveOpen g i)) :
    letI := (baseRing π (projectiveOpen g i)).toAlgebra
    ∃ W : Formula L (Fin b), chartExpression (fun j => allRatio g j i) W = w := by
  letI := (baseRing π (projectiveOpen g i)).toAlgebra
  let x := fun j => allRatio g j i
  have full : Algebra.adjoin L (Set.range x) = ⊤ :=
    all_chart_generates π g (Equiv.refl _) i.val
  have onto : Function.Surjective (aeval (R := L) x) := by
    rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
  obtain ⟨p,hp⟩ := onto w
  obtain ⟨W,rfl⟩ := formula_surj p
  exact ⟨W,(expression_aeval x W).symm.trans hp⟩

#print axioms sectionExpress19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
