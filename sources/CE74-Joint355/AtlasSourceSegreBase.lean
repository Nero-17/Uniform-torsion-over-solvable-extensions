import AtlasSourceSegre
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
theorem sourceClosedBase {Y W T P : Scheme.{0}} (q : Y ⟶ W) (g : Y ⟶ P)
    [IsClosedImmersion (prod.lift q g)] (v : T ⟶ W) :
    IsClosedImmersion (prod.lift (pullback.snd q v) (pullback.fst q v ≫ g)) := by
  let l := prod.lift (pullback.snd q v) (pullback.fst q v ≫ g)
  have h : IsPullback l (pullback.fst q v) (prod.map v (𝟙 P)) (prod.lift q g) := by
    apply IsPullback.of_right (h₁₂ := (prod.fst : T ⨯ P ⟶ T)) _ _ (sourcePullLeft v P)
    · simpa [l] using (IsPullback.of_hasPullback q v).flip
    · apply prod.hom_ext
      · simp [l,pullback.condition]
      · simp [l]
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip inferInstance

theorem sourceTwoStageBase {W Z Y T : Scheme.{0}} (p : Z ⟶ W) (r : Y ⟶ Z)
    {I J : Type} [Fintype I] [Fintype J] (g : Z ⟶ projective I) (h : Y ⟶ projective J)
    [IsClosedImmersion (prod.lift p g)] [IsClosedImmersion (prod.lift r h)]
    (v : T ⟶ W)
    (segre : ∃ s : projective I ⨯ projective J ⟶ projective (I × J), IsClosedImmersion s) :
    ∃ k : pullback (r ≫ p) v ⟶ projective (I × J),
      IsClosedImmersion (prod.lift (pullback.snd (r ≫ p) v) k) := by
  obtain ⟨s,cs⟩ := segre
  have cl := sourceSegreComposite p r g h s
  exact ⟨_,sourceClosedBase (r ≫ p) (prod.lift (r ≫ g) h ≫ s) v⟩
#print axioms sourceTwoStageBase
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
