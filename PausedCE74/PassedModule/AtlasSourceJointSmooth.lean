import AtlasSourceShrinkInside
import Q473Plus.Effect.SmoothProjectiveShrink
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000

theorem sourcePullSmooth {M B : Scheme.{0}} (q : M ⟶ B)
    {U V : B.Opens} (le : V ≤ U) [Smooth (q ∣_ U)] : Smooth (pullback.snd q V.ι) := by
  have sub : Set.range (pullback.fst q V.ι) ⊆ Set.range (q ⁻¹ᵁ U).ι := by
    rintro _ ⟨x,rfl⟩
    have e : q (pullback.fst q V.ι x) = V.ι (pullback.snd q V.ι x) :=
      congrArg (fun f : pullback q V.ι ⟶ B => f x) pullback.condition
    exact ⟨⟨_,show q (pullback.fst q V.ι x) ∈ U from e.symm ▸ le (pullback.snd q V.ι x).property⟩,rfl⟩
  let i := IsOpenImmersion.lift (q ⁻¹ᵁ U).ι _ sub
  have hi : i ≫ (q ⁻¹ᵁ U).ι = pullback.fst q V.ι := IsOpenImmersion.lift_fac _ _ _
  have oi : IsOpenImmersion i := by
    have : IsOpenImmersion (i ≫ (q ⁻¹ᵁ U).ι) := by rw [hi]; infer_instance
    exact IsOpenImmersion.of_comp i (q ⁻¹ᵁ U).ι
  let f := pullback.snd q V.ι
  have sm : Smooth (f ≫ V.ι) := by
    change Smooth (pullback.snd q V.ι ≫ V.ι)
    rw [← pullback.condition, ← hi, Category.assoc, ← morphismRestrict_ι q U]
    infer_instance
  have eq : f = (asIso (pullback.fst (f ≫ V.ι) V.ι)).inv ≫ pullback.snd (f ≫ V.ι) V.ι := by
    simp [← cancel_mono V.ι, pullback.condition]
  change Smooth f
  rw [eq]
  infer_instance

theorem sourceJointSmooth {M D B : Scheme.{0}} [IsIntegral B]
    (q : M ⟶ B) [IsProper q] [LocallyOfFinitePresentation q]
    {K : Type} [Field K] [CharZero K] (t : B ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType t] [Smooth (q ≫ t)] (d : D ⟶ B) [Smooth d] [IsDominant d] :
    ∃ V : B.Opens, Nonempty V ∧ Surjective (pullback.snd d V.ι) ∧ Smooth (pullback.snd q V.ι) := by
  obtain ⟨U,hU,sm⟩ := smooth_projective_shrink q t
  have : Nonempty U := ⟨⟨_,hU⟩⟩
  obtain ⟨V,le,ne,sur⟩ := sourceShrinkInside d U
  exact ⟨V,ne,sur,sourcePullSmooth q le⟩
#print axioms sourceJointSmooth
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
