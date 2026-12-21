import Q473Plus.Effect.ComplexCut
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {k E : Type} [Field k] [Field E] {F : GeometricFamily k}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
theorem FibreAt.compactification (gt : F.FibreAt E)
    {B M U : Scheme.{0}} (q : U ⟶ B) [Surjective q]
    (i : U ⟶ F.X) (u : B ⟶ F.B) (w : i ≫ F.π = q ≫ u)
    [IsImmersion (pullback.lift i q w)]
    (π : M ⟶ B) (j : U ⟶ M) [IsOpenImmersion j] (e : j ≫ π = q)
    (b : Spec (CommRingCat.of E) ⟶ B)
    [IsIntegral (pullback π b)] [Smooth π] [IsProper π]
    {I : Type} [Fintype I] (g : pullback π b ⟶ projective I)
    [IsClosedImmersion (prod.lift (pullback.snd π b) g)]
    (n : ℕ) (hn : 0 < n) (dim : topologicalKrullDim ↥(pullback π b) = n) :
    ∃ D, fixedCanonical (pullback.snd π b) D ∧ ratioDimension (pullback.snd π b) D = n := by
  let a := pullback.fst q b
  let t := pullback.snd q b
  let l := pullback.lift (a ≫ j) t (show (a ≫ j) ≫ π = t ≫ b by
    rw [Category.assoc,e];exact pullback.condition)
  have sq : IsPullback l a (pullback.fst π b) j := by
    apply IsPullback.of_right (h₁₂ := pullback.snd π b) _ _ (IsPullback.of_hasPullback π b).flip
    · simpa [l,e,a,t] using (IsPullback.of_hasPullback q b).flip
    · simp [l]
  have : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have : Nonempty ↥(pullback q b) := t.surjective.nonempty
  have : Nonempty l.opensRange := Nonempty.map l.isoOpensRange.hom inferInstance
  let r := l.isoOpensRange.inv
  have he : r ≫ l = l.opensRange.ι := by simp [r]
  have ht : r ≫ t = l.opensRange.ι ≫ pullback.snd π b := by
    rw [← he,Category.assoc];simp [l]
  have ha : (r ≫ a) ≫ q = (l.opensRange.ι ≫ pullback.snd π b) ≫ b := by
    rw [← ht,Category.assoc,Category.assoc];exact congrArg (r ≫ ·) pullback.condition
  have hi : IsImmersion (pullback.lift (r ≫ a) (l.opensRange.ι ≫ pullback.snd π b) ha) := by
    have eq : pullback.lift (r ≫ a) (l.opensRange.ι ≫ pullback.snd π b) ha = r := by
      apply pullback.hom_ext <;> simp [← ht,a,t]
    rw [eq];infer_instance
  have rel := relative_immersion_comp ha w hi (by infer_instance)
  exact gt (b ≫ u) _ g l.opensRange ((r ≫ a) ≫ i)
    _ n hn dim
#print axioms FibreAt.compactification
end Q473Plus.Effect.Payload.GeometricFamily
