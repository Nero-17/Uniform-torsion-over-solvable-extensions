import GeomUnits05

namespace Q473Plus.Lie.Primes
open Matrix

variable {n : ℕ} {d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]

theorem geomDiag06
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (m : Fin n → ℕ)
    (P : Matrix N (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) N ℂ)
    (hPQ : P * Q = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (r : Fin (m j)) (k : Fin (d j)),
      (Q * ρ x * P) ⟨j,r,k⟩ ⟨j,r,k⟩ = x j k k)
    (i : Fin n) (a b : Fin (d i)) :
    (geomUnit05 ρ i a b).trace = if a = b then (m i : ℂ) else 0 := by
  classical
  have cyc : (Q * geomUnit05 ρ i a b * P).trace = (geomUnit05 ρ i a b).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  rw [← cyc, Matrix.trace, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, geomUnit05, act, Pi.single_eq_same]
    have inner : (∑ k : Fin (d i), Matrix.single a b (1 : ℂ) k k) =
        if a = b then (1 : ℂ) else 0 := by
      rw [Finset.sum_eq_single a]
      · by_cases h : a = b <;> simp [Matrix.single_apply, h, eq_comm]
      · intro k _ hk
        simp [Matrix.single_apply, hk, Ne.symm hk]
      · simp
    simp only [inner]
    by_cases h : a = b <;> simp [h]
  · intro j _ hj
    apply Finset.sum_eq_zero
    rintro ⟨r,k⟩ _
    simp [Matrix.diag_apply, geomUnit05, act, Pi.single_eq_of_ne hj]
  · simp

end Q473Plus.Lie.Primes
