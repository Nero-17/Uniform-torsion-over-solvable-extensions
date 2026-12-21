import WeightedFrame09
namespace Q473Plus.Lie.Primes
open Matrix
variable {n : ℕ} {d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]

theorem weighted_betti11
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (P : Matrix N (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) N ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (r : Fin (m j)) (k : Fin (d j)) (a : N),
      (ρ x * P) a ⟨j,r,k⟩ = ∑ l, P a ⟨j,r,l⟩ * x j l k)
    (U V : Matrix N N ℂ) (inv : V * U = 1) :
    (∀ x y, ((U * ρ x * V) * (U * ρ y * V)).trace =
      ∑ j, (m j : ℂ) * (x j * y j).trace) ∧
    (∀ x, (∀ y, ((U * ρ x * V) * (U * ρ y * V)).trace = 0) → x = 0) ∧
    Function.Injective (fun x => U * ρ x * V) := by
  obtain ⟨pair, _, nd⟩ := weighted_frame09 ρ m hm P Q hPQ hQP act
  have cyc (A B : Matrix N N ℂ) :
      ((U * A * V) * (U * B * V)).trace = (A * B).trace := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (U * A) V U, inv, mul_one,
      Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, inv, one_mul]
  refine ⟨fun x y => (cyc _ _).trans (pair x y), ?_, ?_⟩
  · intro x hx
    exact nd x (fun y => (cyc (ρ x) (ρ y)).symm.trans (hx y))
  · intro x y he
    change U * ρ x * V = U * ρ y * V at he
    apply sub_eq_zero.mp
    apply nd
    intro z
    rw [map_sub, sub_mul, Matrix.trace_sub, sub_eq_zero, ← cyc (ρ x) (ρ z),
      ← cyc (ρ y) (ρ z), he]

end Q473Plus.Lie.Primes
