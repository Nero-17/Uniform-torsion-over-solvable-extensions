import Q473Plus.Effect.RelativeAffine
import Q473Plus.Effect.RelativeConstants
import Q473Plus.Effect.GeometricDomain
namespace Q473Plus.Effect.RelativeConstants
open AlgebraicGeometry IntermediateField
open scoped TensorProduct
variable (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000
theorem primitive_geometry [Algebra.EssFiniteType K L] :
    FiniteDimensional K (algebraicClosure K L) ∧
    ∃ z : algebraicClosure K L, K⟮z⟯ = ⊤ ∧ IsSeparable K z ∧
      ∀ (A : Type) [CommRing A] [Algebra (algebraicClosure K L) A]
        (i : A →ₐ[algebraicClosure K L] L), Function.Injective i →
        GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap (algebraicClosure K L) A))) := by
  obtain ⟨fin,_,_,z,hz,sep⟩ := relative_constants_primitive K L
  refine ⟨fin,z,hz,sep,?_⟩
  intro A _ _ i hi
  have := relative_affine K L A i hi
  exact Q473Plus.Dominance.geometric_integral_of_domain
    (Ω := AlgebraicClosure (algebraicClosure K L)) (k := algebraicClosure K L) (A := A)
#print axioms primitive_geometry
end Q473Plus.Effect.RelativeConstants
