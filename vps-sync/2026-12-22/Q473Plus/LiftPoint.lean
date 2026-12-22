import Q473Plus.SpecQuotient
import Q473Plus.GeometricTorsor
open CategoryTheory AlgebraicGeometry
namespace Q473Plus
variable {G R k : Type} [Group G] [CommRing R] [Algebra ℚ R] [Field k] [Algebra ℚ k]
    (σ : G →* (R ≃ₐ[ℚ] R)) (y : R →ₐ[ℚ] k)
    (z : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (e : z ≫ Spec.map (CommRingCat.ofHom (invariantAlgebra σ).val.toRingHom) =
      specPointEquiv _ _ (y.comp (invariantAlgebra σ).val))

noncomputable def baseLift : AffineLifts σ (y.comp (invariantAlgebra σ).val) := by
  let a := (specPointEquiv R k).symm z
  have he : a.comp (invariantAlgebra σ).val = y.comp (invariantAlgebra σ).val := by
    apply (specPointEquiv _ _).injective
    refine Eq.trans ?_ e
    rw [← show specPointEquiv R k a = z from (specPointEquiv R k).apply_symm_apply z,
      specPointEquiv_apply, specPointEquiv_apply, ← Spec.map_comp]
    rfl
  exact ⟨a,fun r => DFunLike.congr_fun he r⟩

theorem baseLift_spec : specPointEquiv R k (baseLift σ y z e).val = z :=
  (specPointEquiv R k).apply_symm_apply z
end Q473Plus
