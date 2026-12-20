import AtlasSourceCompactFamily
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
theorem sourcePullLeft {X Y : Scheme.{0}} (f : X ⟶ Y) (P : Scheme.{0}) :
    IsPullback (prod.fst : X ⨯ P ⟶ X) (prod.map f (𝟙 P)) f
      (prod.fst : Y ⨯ P ⟶ Y) := by
    refine ⟨⟨by simp⟩, ⟨?_⟩⟩
    refine PullbackCone.IsLimit.mk _ (fun s => prod.lift s.fst (s.snd ≫ prod.snd)) ?_ ?_ ?_
    · intro s; simp
    · intro s
      apply prod.hom_ext
      · simpa using s.condition
      · simp
    · intro s m hm hn
      apply prod.hom_ext
      · simpa using hm
      · simpa using congrArg (fun k : s.pt ⟶ Y ⨯ P => k ≫ prod.snd) hn

theorem sourceClosedLeft {X Y : Scheme.{0}} (f : X ⟶ Y) (P : Scheme.{0})
    [IsClosedImmersion f] : IsClosedImmersion (prod.map f (𝟙 P)) := by
  have h := sourcePullLeft f P
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h inferInstance

theorem sourceClosedRight {X Y : Scheme.{0}} (g : X ⟶ Y) (B : Scheme.{0})
    [IsClosedImmersion g] : IsClosedImmersion (prod.map (𝟙 B) g) := by
  have h : IsPullback (prod.snd : B ⨯ X ⟶ X) (prod.map (𝟙 B) g) g
      (prod.snd : B ⨯ Y ⟶ Y) := by
    refine ⟨⟨by simp⟩, ⟨?_⟩⟩
    refine PullbackCone.IsLimit.mk _ (fun s => prod.lift (s.snd ≫ prod.fst) s.fst) ?_ ?_ ?_
    · intro s; simp
    · intro s
      apply prod.hom_ext
      · simp
      · simpa using s.condition
    · intro s m hm hn
      apply prod.hom_ext
      · simpa using congrArg (fun k : s.pt ⟶ B ⨯ Y => k ≫ prod.fst) hn
      · simpa using hm
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h inferInstance

theorem sourceSegreComposite {Y Z W P Q R : Scheme.{0}} (p : Z ⟶ W) (r : Y ⟶ Z)
    (g : Z ⟶ P) (h : Y ⟶ Q) (s : P ⨯ Q ⟶ R)
    [IsClosedImmersion (prod.lift p g)] [IsClosedImmersion (prod.lift r h)]
    [IsClosedImmersion s] :
    IsClosedImmersion (prod.lift (r ≫ p) (prod.lift (r ≫ g) h ≫ s)) := by
  have cl := sourceClosedLeft (prod.lift p g) Q
  have cr := sourceClosedRight s W
  have e : prod.lift (r ≫ p) (prod.lift (r ≫ g) h ≫ s) =
      prod.lift r h ≫ prod.map (prod.lift p g) (𝟙 Q) ≫
        (Limits.prod.associator W P Q).hom ≫ prod.map (𝟙 W) s := by
    apply prod.hom_ext
    · simp
    · simp only [prod.lift_snd,Category.assoc,prod.map_snd]
      simp only [← Category.assoc]
      congr 1
      apply prod.hom_ext <;> simp
  rw [e]
  infer_instance
#print axioms sourceSegreComposite
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
