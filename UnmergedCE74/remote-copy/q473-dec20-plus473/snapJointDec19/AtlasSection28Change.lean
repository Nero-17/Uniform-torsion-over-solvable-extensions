import AtlasSection28Restrict
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 2500000
noncomputable def projectiveBasicValue28 {I : Type} {X : Scheme.{0}} [IsIntegral X]
    (g : X ⟶ projective I) (k : live g) (s : Γ(X, projectiveOpen g k))
    [Nonempty (X.basicOpen s)] (q : live g) : X.functionField :=
  algebraMap Γ(X, X.basicOpen s) X.functionField
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op (allRatio g q.val k))

theorem projectiveBasicChange28 {I : Type} {X : Scheme.{0}} [IsIntegral X]
    (g : X ⟶ projective I) (k i : live g)
    (s : Γ(X, projectiveOpen g k)) (t : Γ(X, projectiveOpen g i))
    [Nonempty (X.basicOpen s)] [Nonempty (X.basicOpen t)] (j : live g) :
    projectiveBasicValue28 g i t j * projectiveBasicValue28 g k s i =
      projectiveBasicValue28 g k s j ∧ projectiveBasicValue28 g k s i ≠ 0 := by
  unfold projectiveBasicValue28
  rw [projectiveBasicRestrict28 g i t j, projectiveBasicRestrict28 g k s i,
    projectiveBasicRestrict28 g k s j]
  simp only [projective_ratios]
  have hi := (pivots g i).ne_zero
  have hj := (pivots g j).ne_zero
  have hk := (pivots g k).ne_zero
  constructor
  · field_simp
  · exact div_ne_zero (by assumption) (by assumption)
#print axioms projectiveBasicChange28
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
