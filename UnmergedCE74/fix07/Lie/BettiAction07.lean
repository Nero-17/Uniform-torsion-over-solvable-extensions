import GeomDiag06

namespace Q473Plus.Lie.Primes
open Matrix

variable {n : ℕ} {d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]

theorem betti_action_trace07
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (m : Fin n → ℕ)
    (P : Matrix N (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) N ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (r : Fin (m j)) (k : Fin (d j)) (a : N),
      (ρ x * P) a ⟨j,r,k⟩ = ∑ l, P a ⟨j,r,l⟩ * x j l k)
    (i : Fin n) (a b : Fin (d i)) :
    (geomUnit05 ρ i a b).trace = if a = b then (m i : ℂ) else 0 := by
  classical
  refine geomDiag06 ρ m P Q hPQ ?_ i a b
  intro x j r k
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [act, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ l, (Q * P) ⟨j,r,k⟩ ⟨j,r,l⟩ * x j l k) = x j k k
  rw [hQP, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    have ne : (⟨j,r,k⟩ : Σ i, Fin (m i) × Fin (d i)) ≠ ⟨j,r,l⟩ := by
      intro eq
      have he : (r,k) = (r,l) := eq_of_heq (Sigma.mk.inj eq).2
      exact hl (congrArg Prod.snd he).symm
    rw [Matrix.one_apply_ne ne, zero_mul]
  · simp

end Q473Plus.Lie.Primes
