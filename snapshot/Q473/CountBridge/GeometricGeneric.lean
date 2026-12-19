import Q473.CountBridge.GeometricAffine

/-! Geometric integrality of the generic fibre of an affine morphism. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct nonZeroDivisors

namespace Q473.CountBridge

universe u

variable {A k R K : Type u} [CommRing A] [Field k] [CommRing R] [Field K]
    [Algebra A k] [IsFractionRing A k] [Algebra A R] [Algebra A K]
    [Algebra k K] [IsScalarTower A k K] [CharZero k]

/-- Localizing the affine coordinate ring embeds its generic fibre in
the same field. Relative algebraic closedness gives geometric integrality. -/
theorem generic_fiber_integral_of_constants (h : algebraicClosure k K = ⊥)
    (f : R →ₐ[A] K) (hf : Function.Injective f) :
    GeometricallyIntegral (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (Spec.map (CommRingCat.ofHom (algebraMap A k)))) := by
  let g : k ⊗[A] R →ₐ[k] K :=
    Algebra.TensorProduct.lift (Algebra.ofId k K) f (fun _ _ => Commute.all _ _)
  have hg : Function.Injective g := by
    let _ : Algebra R (k ⊗[A] R) := Algebra.TensorProduct.rightAlgebra
    apply IsLocalization.injective_of_map_algebraMap_zero
      (M := Algebra.algebraMapSubmonoid R A⁰) (S := k ⊗[A] R) g.toRingHom
    intro r hr
    change g (1 ⊗ₜ[A] r) = 0 at hr
    have eq : f r = 0 := by simpa [g] using hr
    rw [hf (eq.trans (map_zero f).symm), map_zero]
  refine ⟨?_⟩
  rw [← pullbackSymmetry_hom_comp_fst,
    MorphismProperty.cancel_left_of_respectsIso (geometrically AlgebraicGeometry.IsIntegral),
    ← MorphismProperty.cancel_left_of_respectsIso (geometrically AlgebraicGeometry.IsIntegral)
      (pullbackSpecIso A k R).inv,
    pullbackSpecIso_inv_fst']
  exact (geometricallyIntegral_of_constants h g hg).geometrically_isIntegral

end Q473.CountBridge
