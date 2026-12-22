import Q473Plus.Effect.ClosedOverOpen
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Open
theorem open_square_dim {U X V B T : Scheme.{0}} (i : U ⟶ X) (f : X ⟶ B)
    (p : U ⟶ V) (v : V ⟶ B) [IsOpenImmersion i] [Mono v]
    (w : i ≫ f = p ≫ v) (x : T ⟶ V) :
    topologicalKrullDim ↥(pullback x p) ≤ topologicalKrullDim ↥(pullback (x ≫ v) f) := by
  let a := pullback.fst (x ≫ v) f
  let b := pullback.snd (x ≫ v) f
  let j := pullback.lift (pullback.fst x p) (pullback.snd x p ≫ i)
    (by rw [Category.assoc, w, ← Category.assoc, pullback.condition, Category.assoc] :
      pullback.fst x p ≫ x ≫ v = (pullback.snd x p ≫ i) ≫ f)
  have h : IsPullback j (pullback.snd x p) b i := by
    apply IsPullback.of_right (h₁₂ := a) _ _ (IsPullback.of_hasPullback (x ≫ v) f)
    · have eq : j ≫ a = pullback.fst x p := by simp [j,a]
      rw [eq, w]
      refine ⟨⟨by rw [← Category.assoc, pullback.condition, Category.assoc]⟩, ⟨?_⟩⟩
      apply PullbackCone.IsLimit.mk _ (fun s => pullback.lift s.fst s.snd
        ((cancel_mono v).mp (by simpa only [Category.assoc] using s.condition)))
      · intro s; simp
      · intro s; simp
      · intro s m h₁ h₂
        apply pullback.hom_ext <;> simp_all only [pullback.lift_fst, pullback.lift_snd]
    · simp [j]
  have : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip inferInstance
  exact j.isOpenEmbedding.isInducing.topologicalKrullDim_le
end Q473Open
