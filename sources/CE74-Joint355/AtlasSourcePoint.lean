import Q473Plus.Effect.RelativeAffine
import Q473Plus.Effect.GeometricDomain
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped TensorProduct
open Q473Plus.Dominance Q473Plus.Effect.RelativeConstants
variable {K A : Type} [Field K] [CharZero K] [CommRing A] [IsDomain A]
  [Algebra K A] [IsIntegrallyClosed A]
theorem sourcePointConstants (p : A →ₐ[K] K)
    {F : Type} [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra K F] [IsScalarTower K A F] (x : F) (hx : IsAlgebraic K x) :
    x ∈ Set.range (algebraMap K F) := by
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral A x from hx.isIntegral.tower_top)
  refine ⟨p a,?_⟩
  by_contra ne
  have hi : IsAlgebraic K ((algebraMap K F (p a) - x)⁻¹) :=
    ((isAlgebraic_algebraMap (p a)).sub hx).inv
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral A ((algebraMap K F (p a) - x)⁻¹) from hi.isIntegral.tower_top)
  have e : (algebraMap K A (p a) - a) * b = 1 := by
    apply IsFractionRing.injective A F
    rw [map_mul,map_sub,ha,hb,map_one,← IsScalarTower.algebraMap_apply K A F]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr ne)
  have bad := congrArg p e
  rw [map_mul,map_sub,p.commutes,show algebraMap K K (p a) = p a from rfl,sub_self,zero_mul,map_one] at bad
  exact zero_ne_one bad

open AlgebraicGeometry
theorem sourcePointIntegral (p : A →ₐ[K] K) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  have : IsDomain (FractionRing A ⊗[K] AlgebraicClosure K) :=
    relative_tensor (sourcePointConstants p)
  have : IsDomain (A ⊗[K] AlgebraicClosure K) :=
    transfer_domain (D := AlgebraicClosure K) (IsScalarTower.toAlgHom K A (FractionRing A))
      (IsFractionRing.injective A (FractionRing A))
  exact geometric_integral_of_domain (Ω := AlgebraicClosure K)
#print axioms sourcePointIntegral
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

