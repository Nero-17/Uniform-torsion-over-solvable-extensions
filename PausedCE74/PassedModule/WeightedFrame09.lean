import BettiWeighted08
import BettiTraceBases08

namespace Q473Plus.Lie.Primes
open Matrix
variable {n : ℕ} {d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]

theorem weighted_frame09
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (P : Matrix N (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) N ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (r : Fin (m j)) (k : Fin (d j)) (a : N),
      (ρ x * P) a ⟨j,r,k⟩ = ∑ l, P a ⟨j,r,l⟩ * x j l k) :
    (∀ x y, (ρ x * ρ y).trace = ∑ j, (m j : ℂ) * (x j * y j).trace) ∧
    TraceBases ρ.range
      (fun t : Σ i, Fin (d i) × Fin (d i) => geomUnit05 ρ t.1 t.2.1 t.2.2)
      (fun t => (m t.1 : ℂ)⁻¹ • geomUnit05 ρ t.1 t.2.2 t.2.1) ∧
    ∀ x, (∀ y, (ρ x * ρ y).trace = 0) → x = 0 := by
  classical
  have pair : ∀ x y, (ρ x * ρ y).trace = ∑ j, (m j : ℂ) * (x j * y j).trace := by
    intro x y
    rw [← map_mul]
    exact betti_weighted_trace08 ρ m P Q hPQ hQP act (x*y)
  refine ⟨pair, ?_, ?_⟩
  · apply geomSpan06_bases ρ m hm
    intro i a
    simpa using betti_action_trace07 ρ m P Q hPQ hQP act i a a
  · intro x h
    funext i
    ext a b
    have hz := h (Pi.single i (Matrix.single b a (1 : ℂ)))
    rw [pair, Finset.sum_eq_single i] at hz
    · rw [Pi.single_eq_same] at hz
      have hn : (m i : ℂ) ≠ 0 := by exact_mod_cast (hm i).ne'
      have ht := (mul_eq_zero.mp hz).resolve_left hn
      have coeff : (x i * Matrix.single b a (1 : ℂ)).trace = x i a b := by
        rw [Matrix.trace, Finset.sum_eq_single a]
        · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single b]
          · simp
          · intro l _ hl
            simp [Matrix.single_apply, hl, Ne.symm hl]
          · simp
        · intro k _ hk
          rw [Matrix.diag_apply, Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro l _
          simp [Matrix.single_apply, hk, Ne.symm hk]
        · simp
      rw [coeff] at ht
      exact ht
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp

end Q473Plus.Lie.Primes
