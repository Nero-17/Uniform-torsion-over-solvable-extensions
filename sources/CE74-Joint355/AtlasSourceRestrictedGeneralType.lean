import AtlasSourceShrinkPair
import Q473Plus.Effect.CompactFibre
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
theorem sourceRestrictedGeneralType {K E : Type} [Field K] [Field E]
    (A : GeometricFamily K) (gt : A.FibreAt E)
    {M D : Scheme.{0}} (q : M ⟶ A.B) (d : D ⟶ A.B)
    (i : D ⟶ A.X) (j : D ⟶ M) [IsOpenImmersion i] [IsOpenImmersion j]
    (e : i ≫ A.π = d) (h : j ≫ q = d) (U : A.B.Opens)
    [Surjective (pullback.snd d U.ι)]
    [Smooth (pullback.snd q U.ι)] [IsProper (pullback.snd q U.ι)]
    [GeometricallyIntegral (pullback.snd q U.ι)]
    (b : Spec (CommRingCat.of E) ⟶ U.toScheme)
    {I : Type} [Fintype I] (g : pullback (pullback.snd q U.ι) b ⟶ projective I)
    [IsClosedImmersion (prod.lift (pullback.snd (pullback.snd q U.ι) b) g)]
    (n : ℕ) (hn : 0 < n) (dim : topologicalKrullDim ↥(pullback (pullback.snd q U.ι) b) = n) :
    letI : IsIntegral (pullback (pullback.snd q U.ι) b) :=
      GeometricallyIntegral.geometrically_isIntegral (f := pullback.snd q U.ι) _ _ _ (.of_hasPullback _ _)
    ∃ D, fixedCanonical (pullback.snd (pullback.snd q U.ι) b) D ∧
      ratioDimension (pullback.snd (pullback.snd q U.ι) b) D = n := by
  have integ : IsIntegral (pullback (pullback.snd q U.ι) b) :=
    GeometricallyIntegral.geometrically_isIntegral (f := pullback.snd q U.ι) _ _ _ (.of_hasPullback _ _)
  obtain ⟨l,r,ol,orr,el,er⟩ := sourceShrinkPair A.π q d i j e h U
  have hi : IsImmersion (pullback.lift l (pullback.snd d U.ι) el) := by
    have : IsImmersion (pullback.lift l (pullback.snd d U.ι) el ≫ pullback.fst A.π U.ι) := by
      rw [pullback.lift_fst]
      infer_instance
    exact IsImmersion.of_comp _ (pullback.fst A.π U.ι)
  exact gt.compactification (pullback.snd d U.ι) l U.ι el (pullback.snd q U.ι) r er b g n hn dim
#print axioms sourceRestrictedGeneralType
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
