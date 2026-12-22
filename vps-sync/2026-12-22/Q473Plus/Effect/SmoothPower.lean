import Q473Plus.Effect.RelativeSmooth
import Q473Plus.Effect.TargetStage
namespace Q473Plus.Effect.Payload.GeometricFamily
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {K : Type} [Field K] [CharZero K] {Y T : Scheme.{0}} [IsIntegral T]

theorem dominant_nonempty_smooth [IsIntegral Y] (p : Y ⟶ T) [LocallyOfFinitePresentation p]
    (t : T ⟶ Spec (CommRingCat.of K)) :
    IsDominant p ↔ ∃ U : Y.Opens, Nonempty U ∧ IsAffineOpen U ∧ Smooth (U.ι ≫ p) := by
  constructor
  · intro dom
    obtain ⟨U,aff,mem,le⟩ := exists_isAffineOpen_mem_and_subset (genericRelativeSmooth p t)
    refine ⟨U,⟨⟨_,mem⟩⟩,aff,?_⟩
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun x _ => le x.property)
  · rintro ⟨U,ne,_,sm⟩
    have dom : IsDominant (U.ι ≫ p) := by
      rw [isDominant_iff,DenseRange]
      exact (U.ι ≫ p).isOpenMap.isOpen_range.dense (Set.range_nonempty _)
    rw [isDominant_iff,DenseRange]
    exact dom.denseRange.mono (by rintro _ ⟨x,rfl⟩; exact ⟨U.ι x,rfl⟩)
#print axioms dominant_nonempty_smooth

theorem smooth_power_certificate {W : Scheme.{0}} (π : W ⟶ Spec (CommRingCat.of K))
    {E : Type} [Field E] [CharZero E]
    (f : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of K)) (t : T ⟶ Spec (CommRingCat.of E)) :
    (∃ (D : Scheme.{0}) (_ : IsIntegral D) (j : D ⟶ pullback π f) (p : D ⟶ T),
      IsOpenImmersion j ∧ LocallyOfFinitePresentation p ∧ IsDominant p ∧ p ≫ t = j ≫ pullback.snd _ f) ↔
    ∃ (D : Scheme.{0}) (_ : IsIntegral D) (_ : IsAffine D) (j : D ⟶ pullback π f) (p : D ⟶ T),
      IsOpenImmersion j ∧ Smooth p ∧ p ≫ t = j ≫ pullback.snd _ f := by
  constructor
  · rintro ⟨D,h,j,p,op,ft,dom,eq⟩
    obtain ⟨U,ne,aff,sm⟩ := (dominant_nonempty_smooth p t).mp dom
    exact ⟨U.toScheme,inferInstance,aff,U.ι ≫ j,U.ι ≫ p,inferInstance,sm,by simp only [Category.assoc,eq]⟩
  · rintro ⟨D,h,aff,j,p,op,sm,eq⟩
    refine ⟨D,h,j,p,op,inferInstance,?_,eq⟩
    rw [isDominant_iff,DenseRange]
    exact p.isOpenMap.isOpen_range.dense (Set.range_nonempty _)
#print axioms smooth_power_certificate
end Q473Plus.Effect.Payload.GeometricFamily
