import Mathlib
namespace Q473Plus.Tower17960
variable (p : ℕ) [Fact p.Prime] (T : Type) [AddCommGroup T]

def tower1735 : AddSubgroup (ℕ → T) where
  carrier := {t | (∀ n, p ^ n • t n = 0) ∧
    ∀ m n : ℕ, m ≤ n → p ^ (n - m) • t n = t m}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨fun n => by simp [smul_add, hx.1 n, hy.1 n],
      fun m n h => by simp [smul_add, hx.2 m n h, hy.2 m n h]⟩
  neg_mem' := by
    intro x hx
    exact ⟨fun n => by simp [hx.1 n], fun m n h => by simp [hx.2 m n h]⟩
variable (ℓ : ℕ) (X : Type*) [AddCommGroup X]

def compatible : AddSubgroup (ℕ → X) where
  carrier := {x | x 0 = 0 ∧ ∀ j : ℕ, ℓ • x (j+1) = x j}
  zero_mem' := ⟨rfl, fun _ => smul_zero ℓ⟩
  add_mem' := by
    intro x y hx hy
    constructor
    · change x 0 + y 0 = 0
      rw [hx.1, hy.1, add_zero]
    · intro j
      change ℓ • (x (j+1) + y (j+1)) = x j + y j
      rw [smul_add, hx.2 j, hy.2 j]
  neg_mem' := by
    intro x hx
    constructor
    · change -x 0 = 0
      rw [hx.1, neg_zero]
    · intro j
      change ℓ • (-x (j+1)) = -x j
      rw [smul_neg, hx.2 j]

theorem mem_iff (x : ℕ → T) :
    x ∈ tower1735 p T ↔ x ∈ compatible p T := by
  constructor
  · intro h
    exact ⟨by simpa using h.1 0, fun j => by
      simpa using h.2 j (j+1) (Nat.le_succ j)⟩
  · intro h
    have span (m n : ℕ) (hmn : m ≤ n) : p ^ (n-m) • x n = x m := by
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [show n + 1 - m = n - m + 1 by omega, pow_succ, mul_smul, h.2 n, ih]
    exact ⟨fun n => by simpa [h.1] using span 0 n (Nat.zero_le n), span⟩

theorem tower_eq : tower1735 p T = compatible p T := by
  ext x
  exact mem_iff p T x

theorem projections (x : tower1735 p T) :
    ∃ y : compatible p T, ∀ j : ℕ, y.val j = x.val j :=
  ⟨⟨x.val, (mem_iff p T x.val).mp x.property⟩, fun _ => rfl⟩

end Q473Plus.Tower17960
