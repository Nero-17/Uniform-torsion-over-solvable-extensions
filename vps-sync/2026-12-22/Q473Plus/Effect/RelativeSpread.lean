import Q473Plus.Effect.SmoothSpreadGI
import Q473Plus.Effect.RelativeAffine
import Q473Plus.Effect.TensorFraction
namespace Q473Plus.Effect.RelativeConstants
open AlgebraicGeometry
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option maxHeartbeats 1800000
variable (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
theorem relative_smooth_spread {A B : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
    [Algebra A (algebraicClosure K L)] [IsFractionRing A (algebraicClosure K L)]
    [Algebra A L] [IsScalarTower A (algebraicClosure K L) L]
    (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n A B]
    (f : B →ₐ[A] L) (hf : Function.Injective f) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[A] B)))) := by
  let C := algebraicClosure K L
  obtain ⟨g,hg,_⟩ := Q473Plus.Dominance.tensor_fraction_injective (C := C) f hf
  let e := Algebra.TensorProduct.comm A C B
  let u : C ⊗[A] B →ₐ[C] L := { g.toRingHom.comp e.toRingEquiv.toRingHom with
    commutes' := by
      intro c
      change g (e (c ⊗ₜ[A] (1 : B))) = _
      rw [Algebra.TensorProduct.comm_tmul]
      exact g.commutes c }
  have hu : Function.Injective u := hg.comp e.injective
  have : IsDomain (C ⊗[A] B) := Function.Injective.isDomain u hu
  have := relative_affine K L _ u hu
  apply spread_smooth_gi n A B C (AlgebraicClosure C)
  intro x y h
  apply IsFractionRing.injective A C
  apply (algebraMap C L).injective
  rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,← f.commutes,← f.commutes,h]
#print axioms relative_smooth_spread
end Q473Plus.Effect.RelativeConstants
