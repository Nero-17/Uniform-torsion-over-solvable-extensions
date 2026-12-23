import Mathlib

namespace Q473.X111

variable {α : Type*} {f : ℕ → α} {p d : ℕ}

private theorem shift_mul (hp : ∀ n, f (n + p) = f n) (n k : ℕ) :
    f (n + p * k) = f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]

theorem global_period (pos : 0 < p) (hp : ∀ n, f (n + p) = f n)
    (eventual : ∃ N, ∀ n ≥ N, f (n + d) = f n) :
    ∀ n, f (n + d) = f n := by
  obtain ⟨N, hN⟩ := eventual
  intro n
  have bound : N ≤ p * N := by
    simpa using Nat.mul_le_mul_right N pos
  calc
    f (n + d) = f (n + d + p * N) := (shift_mul hp _ N).symm
    _ = f (n + p * N + d) := by rw [Nat.add_right_comm n d]
    _ = f (n + p * N) := hN _ (by omega)
    _ = f n := shift_mul hp n N

theorem least_period_dvd (pos : 0 < p) (hp : ∀ n, f (n + p) = f n)
    (least : ∀ r : ℕ, 0 < r → (∀ n, f (n + r) = f n) → p ≤ r)
    (eventual : ∃ N, ∀ n ≥ N, f (n + d) = f n) :
    p ∣ d := by
  have hd := global_period pos hp eventual
  have rem : ∀ n, f (n + d % p) = f n := by
    intro n
    calc
      f (n + d % p) = f (n + d % p + p * (d / p)) :=
        (shift_mul hp _ (d / p)).symm
      _ = f (n + d) := by rw [Nat.add_assoc, Nat.mod_add_div]
      _ = f n := hd n
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  exact (Nat.not_le_of_lt (Nat.mod_lt d pos)) (least _ (Nat.pos_of_ne_zero h) rem)

end Q473.X111
