import Q473Plus.Effect.CandidateDominance

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry

theorem atlasDominantSpec {A R : Type} [CommRing A] [IsDomain A] [CommRing R]
    [Algebra ℂ A] [Algebra ℂ R]
    (f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A)) [IsDominant f]
    (sq : f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) :
    ∃ σ : A →ₐ[ℂ] R, Function.Injective σ ∧ Spec.map (CommRingCat.ofHom σ.toRingHom) = f := by
  have e : CommRingCat.ofHom (algebraMap ℂ A) ≫ Spec.preimage f =
      CommRingCat.ofHom (algebraMap ℂ R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact sq
  let σ : A →ₐ[ℂ] R := ⟨(Spec.preimage f).hom, fun z =>
    congrArg (fun u : CommRingCat.of ℂ ⟶ CommRingCat.of R => u.hom z) e⟩
  have eq : Spec.map (CommRingCat.ofHom σ.toRingHom) = f := Spec.map_preimage f
  refine ⟨σ, ?_, eq⟩
  apply (candidate_dominant_iff (𝟙 (Spec (CommRingCat.of A))) σ.toRingHom).mp
  rw [Category.comp_id, eq]
  infer_instance

#print axioms atlasDominantSpec
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
