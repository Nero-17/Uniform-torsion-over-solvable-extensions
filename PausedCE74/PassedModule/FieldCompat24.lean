import FactorDiag12


namespace Q473Plus.Lie.Primes
open scoped TensorProduct

theorem fieldCompat24 {n k : ℕ} {m d : Fin n → ℕ} {T R : Type}
    [AddCommGroup T] [Ring R]
    (bZ : Module.Basis (Fin k) ℤ T)
    (U : R → Module.End ℤ T)
    (B : ((Σ i, Fin (m i) × Fin (d i)) → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))
    (α : ℂ ⊗[ℤ] R →ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (act : ∀ s v, (LinearMap.toMatrix (bZ.baseChange ℂ) (bZ.baseChange ℂ)
      ((U s).baseChange ℂ)).mulVec (B v) =
        B (directBlock12 m (α ((1 : ℂ) ⊗ₜ[ℤ] s)) v)) :
    ∀ s, factorRep12 B (α ((1 : ℂ) ⊗ₜ[ℤ] s)) =
      LinearMap.toMatrix (bZ.baseChange ℂ) (bZ.baseChange ℂ) ((U s).baseChange ℂ) := by
  intro s
  apply Matrix.toLin'.injective
  change Matrix.toLin' (LinearMap.toMatrix' B.toLinearMap *
    LinearMap.toMatrix' (directBlock12 m (α ((1 : ℂ) ⊗ₜ[ℤ] s))) *
    LinearMap.toMatrix' B.symm.toLinearMap) = _
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  change B (directBlock12 m (α ((1 : ℂ) ⊗ₜ[ℤ] s)) (B.symm v)) =
    (LinearMap.toMatrix (bZ.baseChange ℂ) (bZ.baseChange ℂ)
      ((U s).baseChange ℂ)).mulVec v
  simpa only [B.apply_symm_apply] using (act s (B.symm v)).symm

end Q473Plus.Lie.Primes

