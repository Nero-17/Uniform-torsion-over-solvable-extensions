import SearchNormalPoint
import Q473Plus.Effect.RelativeAffine
import Q473Plus.Effect.GeometricDomain

namespace Q473Plus.Effect.RelativeConstants
open AlgebraicGeometry
open scoped TensorProduct

set_option synthInstance.maxSize 4500
set_option maxHeartbeats 1500000

theorem normal_point_geometricallyIntegral {K A : Type} [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Algebra K A] [IsIntegrallyClosed A] (p : A →ₐ[K] K) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  haveI : IsDomain (FractionRing A ⊗[K] AlgebraicClosure K) :=
    Q473Plus.Dominance.relative_tensor
      (Q473Plus.Dominance.normal_point_closed (E := FractionRing A) p)
  haveI : IsDomain (A ⊗[K] AlgebraicClosure K) :=
    transfer_domain (IsScalarTower.toAlgHom K A (FractionRing A))
      (IsFractionRing.injective A (FractionRing A))
  exact Q473Plus.Dominance.geometric_integral_of_domain (Ω := AlgebraicClosure K)

#print axioms normal_point_geometricallyIntegral
end Q473Plus.Effect.RelativeConstants
