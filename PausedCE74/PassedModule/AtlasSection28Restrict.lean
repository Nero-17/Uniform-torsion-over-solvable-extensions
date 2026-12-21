import AtlasSectionProjective
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 2000000
theorem projectiveBasicRestrict28 {I : Type} {X : Scheme.{0}} [IsIntegral X]
    (g : X ⟶ projective I) (k : live g) (s : Γ(X, projectiveOpen g k))
    [Nonempty (X.basicOpen s)] (q : live g) :
    algebraMap Γ(X, X.basicOpen s) X.functionField
      (X.presheaf.map (homOfLE (X.basicOpen_le s)).op (allRatio g q.val k)) =
      ratioGeneric g q k := by
  have hp : genericPoint X ∈ X.basicOpen s :=
    ((genericPoint_spec X).mem_open_set_iff (X.basicOpen s).isOpen).mpr
      (by simpa using (show Nonempty (X.basicOpen s) from inferInstance))
  exact ConcreteCategory.congr_hom
    (X.presheaf.germ_res (homOfLE (X.basicOpen_le s)) (genericPoint X) hp)
    (allRatio g q.val k)
#print axioms projectiveBasicRestrict28
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
