import AtlasSourcePowerOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000

private theorem sourceBaseOpen {X Y S T : Scheme.{0}} (p : X ⟶ S) (q : Y ⟶ S)
    (i : X ⟶ Y) [IsOpenImmersion i] (e : i ≫ q = p) (g : T ⟶ S) :
    ∃ j : pullback p g ⟶ pullback q g, IsOpenImmersion j ∧
      j ≫ pullback.snd q g = pullback.snd p g := by
  subst p
  refine ⟨(pullbackRightPullbackFstIso q g i).inv ≫ pullback.snd _ _, inferInstance, ?_⟩
  simp only [Category.assoc,pullbackRightPullbackFstIso_inv_snd_snd]

theorem sourcePowerBaseOpen {K : Type} [Field K] (F G : GeometricFamily K)
    (u : F.X ⟶ G.X) (v : F.B ⟶ G.B) [IsOpenImmersion u] [IsOpenImmersion v]
    (eq : u ≫ G.π = F.π ≫ v) (ev : v ≫ G.t = F.t) (n : ℕ)
    {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of K)) :
    ∃ j : pullback (F.powers.q n ≫ F.t) g ⟶ pullback (G.powers.q n ≫ G.t) g,
      IsOpenImmersion j ∧ j ≫ pullback.snd _ g = pullback.snd _ g := by
  obtain ⟨i,hi,ei⟩ := sourcePowerOpen F G u v eq n
  exact sourceBaseOpen _ _ i (by rw [← Category.assoc, ei, Category.assoc, ev]) g
#print axioms sourcePowerBaseOpen
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
