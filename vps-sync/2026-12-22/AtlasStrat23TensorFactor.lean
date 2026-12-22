import AtlasStrat23Model
import Mathlib.RingTheory.TensorProduct.Maps

namespace Q473Plus.Effect.FiniteProof.Strat22
open scoped TensorProduct

variable {A : Type*} [CommRing A] (I : Ideal A) (Ω S : Type*)
    [Field Ω] [CommRing S] [Algebra A Ω] [Algebra A S]
    [Algebra (A ⧸ I) Ω] [Algebra (A ⧸ I) S]
    [IsScalarTower A (A ⧸ I) Ω] [IsScalarTower A (A ⧸ I) S]

noncomputable def chartTensorFactor :
    Ω ⊗[A] S ≃ₐ[Ω] Ω ⊗[A ⧸ I] S := by
  letI : TensorProduct.CompatibleSMul A (A ⧸ I) Ω S :=
    .of_algebraMap_surjective _ _ (show Function.Surjective (algebraMap A (A ⧸ I)) from Ideal.Quotient.mk_surjective)
  exact (Algebra.TensorProduct.equivOfCompatibleSMul A (A ⧸ I) Ω Ω S).symm

theorem chartTensorFactor_tmul (x : Ω) (s : S) :
    chartTensorFactor I Ω S (x ⊗ₜ[A] s) = x ⊗ₜ[A ⧸ I] s := rfl

theorem chartTensorFactor_symm_tmul (x : Ω) (s : S) :
    (chartTensorFactor I Ω S).symm (x ⊗ₜ[A ⧸ I] s) = x ⊗ₜ[A] s := rfl

#print axioms chartTensorFactor
end Q473Plus.Effect.FiniteProof.Strat22
