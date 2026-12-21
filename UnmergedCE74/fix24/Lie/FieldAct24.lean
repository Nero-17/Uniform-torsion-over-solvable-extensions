import FactorDiag12
import FieldTensor12

namespace Q473Plus.Lie.Primes
open scoped TensorProduct

theorem fieldAct24 {n k : ℕ} {m d : Fin n → ℕ} {T R J : Type}
    [AddCommGroup T] [Ring R]
    (bZ : Module.Basis (Fin k) ℤ T) (rZ : Module.Basis J ℤ R)
    (U : J → Module.End ℤ T)
    (B : ((Σ i, Fin (m i) × Fin (d i)) → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))
    (α : ℂ ⊗[ℤ] R →ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (act : ∀ s v, (LinearMap.toMatrix (bZ.baseChange ℂ) (bZ.baseChange ℂ)
      ((U s).baseChange ℂ)).mulVec (B v) =
        B (directBlock12 m (α ((1 : ℂ) ⊗ₜ[ℤ] rZ s)) v)) :
    ∀ s, LinearMap.toMatrix (bZ.baseChange ℂ) (bZ.baseChange ℂ)
      ((U s).baseChange ℂ) ∈ (factorRep12 B).range := by
  intro s
  refine ⟨α ((1 : ℂ) ⊗ₜ[ℤ] rZ s), ?_⟩
  apply Matrix.toLin'.injective
  change Matrix.toLin' (LinearMap.toMatrix' B.toLinearMap *
    LinearMap.toMatrix' (directBlock12 m (α ((1 : ℂ) ⊗ₜ[ℤ] rZ s))) *
    LinearMap.toMatrix' B.symm.toLinearMap) = _
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  change B (directBlock12 m (α ((1 : ℂ) ⊗ₜ[ℤ] rZ s)) (B.symm v)) =
    (LinearMap.toMatrix (bZ.baseChange ℂ) (bZ.baseChange ℂ)
      ((U s).baseChange ℂ)).mulVec v
  simpa only [B.apply_symm_apply] using (act s (B.symm v)).symm

end Q473Plus.Lie.Primes
