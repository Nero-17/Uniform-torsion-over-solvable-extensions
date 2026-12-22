import Q473Plus.Effect.SeedAtlas
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.LocalProperties.Reduced
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped TensorProduct
variable {K R L : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Field L] [Algebra K L] [FiniteDimensional K L]

theorem tensor_field_reduced (K F L : Type) [Field K] [Field F] [Algebra K F]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsReduced (F ⊗[K] L) := by
  have : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  exact Algebra.FormallyUnramified.isReduced_of_field F _

theorem tensor_reduced_of_embedding {F : Type} [Field F] [Algebra K F]
    [Algebra.IsSeparable K L] (e : R →ₐ[K] F) (inj : Function.Injective e) :
    IsReduced (R ⊗[K] L) := by
  have := tensor_field_reduced K F L
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := L) e.toLinearMap
    (show Function.Injective e.toLinearMap from inj)
  apply isReduced_of_injective (Algebra.TensorProduct.map e (AlgHom.id K L))
  have eq : (Algebra.TensorProduct.map e (AlgHom.id K L)).toLinearMap =
      e.toLinearMap.rTensor L := by ext; simp
  rw [← eq] at hi
  exact hi

theorem tensor_domain_reduced (K R L : Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsReduced (R ⊗[K] L) := by
  let e := IsScalarTower.toAlgHom K R (FractionRing R)
  have inj : Function.Injective e := IsFractionRing.injective R (FractionRing R)
  exact tensor_reduced_of_embedding e inj

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
theorem seed_tensor_reduced [CharZero K] {a : Ranked K} {n : ℕ} (C : SeedAtlas a n) :
    IsReduced (C.R ⊗[K] L) ∧ ∀ h : C.R ⊗[K] L, IsReduced (Localization.Away h) := by
  have := tensor_domain_reduced K C.R L
  exact ⟨this,fun h => by unfold Localization.Away; infer_instance⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
