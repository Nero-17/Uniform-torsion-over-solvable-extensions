import Q473Plus.InvariantLift
open AlgebraicGeometry CategoryTheory
namespace Q473Plus
noncomputable def specPointEquiv (R L : Type) [CommRing R] [Algebra ℚ R] [Field L] [Algebra ℚ L] :
    (R →ₐ[ℚ] L) ≃ (Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R)) where
  toFun f := Spec.map (CommRingCat.ofHom f.toRingHom)
  invFun x := { (Spec.preimage x).hom with commutes' := (Spec.preimage x).hom.map_rat_algebraMap }
  left_inv f := by
    have e : Spec.preimage (Spec.map (CommRingCat.ofHom f.toRingHom)) =
        CommRingCat.ofHom f.toRingHom := Spec.map_injective (Spec.map_preimage _)
    exact AlgHom.ext fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) r
  right_inv x := Spec.map_preimage x

theorem specPointEquiv_apply (R L : Type) [CommRing R] [Algebra ℚ R] [Field L] [Algebra ℚ L]
    (f : R →ₐ[ℚ] L) :
    specPointEquiv R L f = Spec.map (CommRingCat.ofHom f.toRingHom) := rfl

variable {G R L : Type} [Group G] [CommRing R] [Algebra ℚ R]

theorem spec_invariant_lift (σ : G →* (R ≃ₐ[ℚ] R)) [Finite G] [Algebra.FiniteType ℚ R]
    [Field L] [Algebra ℚ L] [IsAlgClosed L]
    (x : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (invariantAlgebra σ)))
    (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (invariantAlgebra σ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ L))) :
    ∃ y : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R),
      y ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ R)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℚ L)) ∧
      y ≫ Spec.map (CommRingCat.ofHom (algebraMap (invariantAlgebra σ) R)) = x := by
  have base : CommRingCat.ofHom (algebraMap ℚ (invariantAlgebra σ)) ≫ Spec.preimage x =
      CommRingCat.ofHom (algebraMap ℚ L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, hx]
  let a : invariantAlgebra σ →ₐ[ℚ] L :=
    { (Spec.preimage x).hom with
      commutes' := fun q => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom base) q }
  obtain ⟨b,hb⟩ := invariant_lift σ a
  refine ⟨Spec.map (CommRingCat.ofHom b.toRingHom),?_,?_⟩
  · rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext b.commutes
  · rw [← Spec.map_comp]
    refine Eq.trans (congrArg Spec.map ?_) (Spec.map_preimage x)
    apply CommRingCat.hom_ext
    exact RingHom.ext hb
end Q473Plus

