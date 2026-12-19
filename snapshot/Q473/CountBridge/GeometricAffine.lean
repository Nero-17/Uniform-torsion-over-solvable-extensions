import Q473.CountBridge.GeometricSpecialization

/-! Geometric integrality of affine charts from the relative constants
of their function field, as needed for the generic fibre in Section 3. -/

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory
namespace Q473.CountBridge

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [CharZero k]
    {R : Type u} [CommRing R] [Algebra k R]

/-- A subalgebra of the function field stays a domain after any extension
of the ground field. -/
theorem affine_geometric_tensor_domain (h : algebraicClosure k K = ⊥)
    (f : R →ₐ[k] K) (hf : Function.Injective f)
    (L : Type u) [Field L] [Algebra k L] : IsDomain (R ⊗[k] L) := by
  have := geometric_tensor_domain h L
  let g := Algebra.TensorProduct.map f (AlgHom.id k L)
  have hg : Function.Injective g :=
    Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf
  exact hg.isDomain g.toRingHom

/-- Test geometric integrality on every field-valued point of the base. -/
theorem geometricallyIntegral_of_constants (h : algebraicClosure k K = ⊥)
    (f : R →ₐ[k] K) (hf : Function.Injective f) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
  refine ⟨geometrically_iff_of_commRing.mpr ?_⟩
  intro L _ _ Y fst snd sq
  have : IsIntegral (Spec (CommRingCat.of (R ⊗[k] L))) :=
    (affine_isIntegral_iff _).mpr (affine_geometric_tensor_domain h f hf L)
  exact IsIntegral.of_isIso ((pullbackSpecIso k R L).inv ≫ sq.isoPullback.inv)

theorem geometricallyIrreducible_of_constants (h : algebraicClosure k K = ⊥)
    (f : R →ₐ[k] K) (hf : Function.Injective f) :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
  have := geometricallyIntegral_of_constants h f hf
  infer_instance

end Q473.CountBridge
