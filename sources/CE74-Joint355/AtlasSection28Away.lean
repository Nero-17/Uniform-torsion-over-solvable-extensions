import AtlasSection28Inverse
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem sectionPrincipalAway28 {L : Type} [Field L] {b : ℕ}
    {X : Scheme.{0}} [IsIntegral X] {V : X.Opens} (aff : IsAffineOpen V)
    [Algebra L Γ(X,V)]
    (x : Fin b → Γ(X,V)) (E : List (Formula L (Fin b))) (u : Formula L (Fin b))
    (full : Algebra.adjoin L (Set.range x) = ⊤) (rel : relations x E)
    [Nonempty (X.basicOpen (chartExpression x u))]
    [Algebra L Γ(X,X.basicOpen (chartExpression x u))]
    [IsScalarTower L Γ(X,V) Γ(X,X.basicOpen (chartExpression x u))] :
    let U := X.basicOpen (chartExpression x u)
    ∃ y : Fin (b+1) → Γ(X,U),
      (∀ j : Fin b, y j.succ = algebraMap Γ(X,V) Γ(X,U) (x j)) ∧
      Algebra.adjoin L (Set.range y) = ⊤ ∧ relations y (principalList22 E u) ∧
      y 0 * algebraMap Γ(X,V) Γ(X,U) (chartExpression x u) = 1 ∧
      algebraMap Γ(X,U) X.functionField (y 0) *
        algebraMap Γ(X,U) X.functionField
          (algebraMap Γ(X,V) Γ(X,U) (chartExpression x u)) = 1 := by
  letI := aff.isLocalization_basicOpen (chartExpression x u)
  exact sectionPrincipalInverse28 (X := X) (V := V) x E u full rel
#print axioms sectionPrincipalAway28
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
