import FactorDiag12

namespace Q473Plus.Lie.Primes
open Matrix Q473.ModelBridge Q473.Variety
variable {n : ℕ} {m d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]
    (B : ((Σ i, Fin (m i) × Fin (d i)) → ℂ) ≃ₗ[ℂ] (N → ℂ))

theorem factor_range12 {K : Type} [Field K] {A : AbelianVariety K}
    (h : NoGeometricCMFactor A) {g : ℕ} {gX t s deg : Fin n → ℕ}
    (w : ∀ i, FactorWitness A (gX i) (t i) (s i) (deg i))
    (le : ∀ i, gX i ≤ g)
    (copies : ∀ i, Fin (m i) ≃ Fin (t i) × Fin (s i)) :
    let U := geomUnit05 (factorRep12 B)
    let E := (factorRep12 B).range
    (∀ i, 2 ≤ m i ∧ m i ≤ 2*g) ∧
    (∀ i a b c k, U i a b * U i c k = if b = c then U i a k else 0) ∧
    (∀ i j, i ≠ j → ∀ a b c k, U i a b * U j c k = 0) ∧
    (∑ i, ∑ a, U i a a) = 1 ∧
    (∀ i a, (U i a a).trace = (m i : ℂ)) ∧
    (∀ i a b, U i a b ∈ E) ∧
    (∀ z ∈ E, ∃ c : (Σ i, Fin (d i) × Fin (d i)) → ℂ,
      z = ∑ r, c r • U r.1 r.2.1 r.2.2) := by
  let ρ := factorRep12 B
  refine ⟨?_, geomUnit05_mul ρ, geomUnit05_orth ρ, geomSpan06_one ρ,
    ?_, ?_, geomSpan06_range ρ⟩
  · intro i
    have hm : m i = t i * s i := by
      simpa only [Fintype.card_fin, Fintype.card_prod] using Fintype.card_congr (copies i)
    rw [hm]
    exact trace_factor_bounds_ce74 w h le i
  · intro i a
    have act : ∀ (x : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ)
        (j : Fin n) (r : Fin (m j)) (k : Fin (d j)),
        (LinearMap.toMatrix' B.symm.toLinearMap * ρ x * LinearMap.toMatrix' B.toLinearMap)
          ⟨j,r,k⟩ ⟨j,r,k⟩ = x j k k := by
      have hQP : LinearMap.toMatrix' B.symm.toLinearMap * LinearMap.toMatrix' B.toLinearMap = 1 := frameInv12 B.symm
      intro x j r k
      change (LinearMap.toMatrix' B.symm.toLinearMap *
        (LinearMap.toMatrix' B.toLinearMap * directMatrix12 m x * LinearMap.toMatrix' B.symm.toLinearMap) *
        LinearMap.toMatrix' B.toLinearMap) ⟨j,r,k⟩ ⟨j,r,k⟩ = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
        Matrix.mul_assoc, hQP, Matrix.mul_one]
      simp [directMatrix12, LinearMap.toMatrix'_apply, directBlock12, Matrix.mulVec,
        dotProduct, Pi.single_apply]
    simpa using geomDiag06 ρ m _ _ (frameInv12 B) act i a a
  · intro i a b
    exact ⟨Pi.single i (Matrix.single a b (1 : ℂ)), rfl⟩

end Q473Plus.Lie.Primes

