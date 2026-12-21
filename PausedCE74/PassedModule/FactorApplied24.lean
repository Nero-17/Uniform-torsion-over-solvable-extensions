import FactorSpan13
import FieldCompat24

namespace Q473Plus.Lie.Primes
open scoped TensorProduct

theorem factorApplied24 {n k : ℕ} {m d : Fin n → ℕ} {T R : Type}
    [AddCommGroup T] [Ring R]
    (bZ : Module.Basis (Fin k) ℤ T) (U : R → Module.End ℤ T)
    (B : ((Σ i, Fin (m i) × Fin (d i)) → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))
    (α : (ℂ ⊗[ℤ] R) →ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (surj : Function.Surjective α)
    (act : ∀ r v, (LinearMap.toMatrix (bZ.baseChange ℂ) (bZ.baseChange ℂ)
      ((U r).baseChange ℂ)).mulVec (B v) =
        B (directBlock12 m (α ((1 : ℂ) ⊗ₜ[ℤ] r)) v)) :
    (factorRep12 B).range.toSubmodule = Submodule.span ℂ (Set.range
      (fun r => LinearMap.toMatrix (bZ.baseChange ℂ) (bZ.baseChange ℂ)
        ((U r).baseChange ℂ))) := by
  exact factorRange_integralSpan13 α surj (factorRep12 B)
    (fun r => LinearMap.toMatrix (bZ.baseChange ℂ) (bZ.baseChange ℂ)
      ((U r).baseChange ℂ)) (fieldCompat24 bZ U B α act)

end Q473Plus.Lie.Primes
