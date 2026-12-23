import Mathlib

namespace Q473.X2363

def primes (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter Nat.Prime

theorem mem_primes {n p : ℕ} : p ∈ primes n ↔ p ≤ n ∧ Nat.Prime p := by
  simp [primes, Nat.lt_succ_iff]

variable (P : ℕ → ℕ → ℕ) (Valid : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (solve : ∀ g d h p : ℕ, 0 < g → 0 < d → Nat.Prime p →
      {e : ℕ // Valid g d h p e})

def exponent (g d h : ℕ) (hg : 0 < g) (hd : 0 < d) (p : ℕ) : ℕ :=
  if hp : p ∈ primes (P g d) then
    (solve g d h p hg hd (mem_primes.mp hp).2).val
  else 0

theorem exponent_correct (g d h : ℕ) (hg : 0 < g) (hd : 0 < d)
    (p : ℕ) (hle : p ≤ P g d) (hp : Nat.Prime p) :
    Valid g d h p (exponent P Valid solve g d h hg hd p) := by
  have hm : p ∈ primes (P g d) := mem_primes.mpr ⟨hle, hp⟩
  rw [exponent, dif_pos hm]
  exact (solve g d h p hg hd (mem_primes.mp hm).2).property

def bound (g d h : ℕ) (hg : 0 < g) (hd : 0 < d) : ℕ :=
  ∏ p ∈ primes (P g d), p ^ (2 * g * exponent P Valid solve g d h hg hd p)

theorem bound_spec (g d h : ℕ) (hg : 0 < g) (hd : 0 < d) :
    ∃ e : ℕ → ℕ, (∀ p ∈ primes (P g d), Valid g d h p (e p)) ∧
      bound P Valid solve g d h hg hd =
        ∏ p ∈ primes (P g d), p ^ (2 * g * e p) := by
  refine ⟨exponent P Valid solve g d h hg hd, ?_, rfl⟩
  intro p hm
  exact exponent_correct P Valid solve g d h hg hd p
    (mem_primes.mp hm).1 (mem_primes.mp hm).2

end Q473.X2363
