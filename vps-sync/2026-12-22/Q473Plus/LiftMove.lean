import Q473Plus.GeometricTorsor
import Q473Plus.SpecQuotient
open AlgebraicGeometry CategoryTheory
namespace Q473Plus
variable {G R k : Type} [Group G] [CommRing R] [Algebra ℚ R] [Field k] [Algebra ℚ k]
theorem lift_move (σ : G →* (R ≃ₐ[ℚ] R)) (q : invariantAlgebra σ →ₐ[ℚ] k)
    (z w : AffineLifts σ q) (g : G)
    (eq : specPointEquiv _ _ w.val = specPointEquiv _ _ z.val ≫
      Spec.map (CommRingCat.ofHom (σ g⁻¹).toRingEquiv.toRingHom)) :
    w = g • z := by
  apply Subtype.ext
  apply (specPointEquiv R k).injective
  rw [eq, specPointEquiv_apply, ← Spec.map_comp]
  rfl
end Q473Plus

