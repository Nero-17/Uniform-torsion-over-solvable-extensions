import BettiAction07

namespace Q473Plus.Lie.Primes
open Matrix

variable {n : ℕ} {d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]

theorem betti_weighted_trace08
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (m : Fin n → ℕ)
    (P : Matrix N (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) N ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (r : Fin (m j)) (k : Fin (d j)) (a : N),
      (ρ x * P) a ⟨j,r,k⟩ = ∑ l, P a ⟨j,r,l⟩ * x j l k)
    (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (ρ x).trace = ∑ j, (m j : ℂ) * (x j).trace := by
  classical
  have cyc : (Q * ρ x * P).trace = (ρ x).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  rw [← cyc, Matrix.trace, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  have diagEq (r : Fin (m j)) (k : Fin (d j)) :
      (Q * ρ x * P) ⟨j,r,k⟩ ⟨j,r,k⟩ = x j k k := by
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
  
  
  simp only [Matrix.diag_apply, diagEq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rfl

end Q473Plus.Lie.Primes
