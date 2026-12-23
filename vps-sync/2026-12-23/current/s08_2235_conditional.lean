import Mathlib

namespace Q473Plus.S08

theorem conditional2235 {R V I D E : Type*} [CommRing R]
    (ℓ : R) (N A n c h k : ℕ) (B : ℕ → ℕ) (hn : 1 ≤ n)
    (bracket : ℕ → D → V → I → R) (derived : ℕ → E → V → I → R)
    (v : V)
    (witness : ∃ d i, ¬ ℓ ^ (A * (n + c)) ∣ bracket N d v i)
    (vanish : ∀ e i, ℓ ^ k ∣ derived h e v i)
    (growth : ∀ (x : V) (d : D) (i : I) (t : ℕ),
      (¬ ℓ ^ (t + 1) ∣ bracket N d x i) →
      (∀ e, ℓ ^ k ∣ derived h e x i) →
      k ≤ B N * (t + 1) * 2 ^ h) :
    k ≤ B N * A * (n + c) * 2 ^ h ∧
    B N * A * (n + c) * 2 ^ h ≤ B N * A * (1 + c) * n * 2 ^ h := by
  obtain ⟨d, i, hi⟩ := witness
  have nz : A * (n + c) ≠ 0 := by
    intro hz
    apply hi
    rw [hz, pow_zero]
    exact one_dvd _
  have ht : A * (n + c) - 1 + 1 = A * (n + c) := by omega
  constructor
  · have bound := growth v d i (A * (n + c) - 1) (by rw [ht]; exact hi)
      (fun e => vanish e i)
    rw [ht, ← Nat.mul_assoc (B N) A (n + c)] at bound
    exact bound
  · have hc : c ≤ c * n := by simpa using Nat.mul_le_mul_left c hn
    have aux : n + c ≤ (1 + c) * n := by rw [Nat.add_mul, one_mul]; omega
    rw [Nat.mul_assoc (B N * A) (1 + c) n]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ aux)

end Q473Plus.S08
