import AtlasSection28Away
import AtlasSection28Tower
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem sectionCoverCoordinates30 {L : Type} [Field L] {b : ℕ}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    {V : X.Opens} (aff : IsAffineOpen V)
    (x : Fin b → Γ(X,V)) (E : List (Formula L (Fin b))) (u : Formula L (Fin b)) :
    letI := (baseRing π V).toAlgebra
    Algebra.adjoin L (Set.range x) = ⊤ → relations x E →
    ∀ _hne : Nonempty (X.basicOpen (chartExpression x u)),
    let U := X.basicOpen (chartExpression x u)
    letI := (baseRing π U).toAlgebra
    ∃ y : Fin (b+1) → Γ(X,U),
      (∀ j : Fin b, y j.succ = algebraMap Γ(X,V) Γ(X,U) (x j)) ∧
      Algebra.adjoin L (Set.range y) = ⊤ ∧ relations y (principalList22 E u) ∧
      y 0 * algebraMap Γ(X,V) Γ(X,U) (chartExpression x u) = 1 ∧
      algebraMap Γ(X,U) X.functionField (y 0) *
        algebraMap Γ(X,U) X.functionField
          (algebraMap Γ(X,V) Γ(X,U) (chartExpression x u)) = 1 := by
  letI := (baseRing π V).toAlgebra
  intro full rel hne U
  letI := (baseRing π U).toAlgebra
  letI : IsScalarTower L Γ(X,V) Γ(X,U) :=
    sectionPrincipalTower28 π aff (chartExpression x u)
  exact sectionPrincipalAway28 aff x E u full rel
#print axioms sectionCoverCoordinates30
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
