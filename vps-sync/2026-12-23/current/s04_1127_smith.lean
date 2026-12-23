import Mathlib

namespace Q473.Smith1127

variable (A : Type*) [AddCommGroup A]

abbrev torsion (n : ℕ) := {x : A // n • x = 0}

abbrev graphKernel (q : ℕ) := {p : A × A //
  q • ((2 : ℕ) • p.1 + p.2) = 0 ∧ q • (p.1 + (2 : ℕ) • p.2) = 0}

variable {A}

private theorem eliminate (q : ℕ) (x y : A)
    (h : q • ((2 : ℕ) • x + y) = 0) :
    q • (x + (2 : ℕ) • y) = 0 ↔ (3 * q) • x = 0 := by
  have e : x + (2 : ℕ) • y =
      ((2 : ℕ) • x + y) + ((2 : ℕ) • x + y) - (3 : ℕ) • x := by abel
  rw [e, smul_sub, smul_add, h, add_zero, zero_sub, neg_eq_zero,
    Nat.mul_comm 3 q, mul_smul]

variable (A)

def graphEquiv (q : ℕ) : graphKernel A q ≃ torsion A q × torsion A (3 * q) where
  toFun p := (⟨(2 : ℕ) • p.val.1 + p.val.2, p.property.1⟩,
    ⟨p.val.1, (eliminate q _ _ p.property.1).mp p.property.2⟩)
  invFun t := by
    let x := t.2.val
    let y := t.1.val - (2 : ℕ) • x
    have h : q • ((2 : ℕ) • x + y) = 0 := by
      dsimp only [y]
      rw [show (2 : ℕ) • x + (t.1.val - (2 : ℕ) • x) = t.1.val by abel]
      exact t.1.property
    exact ⟨(x, y), h, (eliminate q x y h).mpr t.2.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (2 : ℕ) • p.val.1 + p.val.2 - (2 : ℕ) • p.val.1 = p.val.2
      abel
  right_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      change (2 : ℕ) • t.2.val + (t.1.val - (2 : ℕ) • t.2.val) = t.1.val
      abel
    · rfl

theorem graphKernel_card (q a : ℕ)
    (hq : Nat.card (torsion A q) = q ^ (2 * a))
    (h3q : Nat.card (torsion A (3 * q)) = (3 * q) ^ (2 * a)) :
    Nat.card (graphKernel A q) = (3 * q ^ 2) ^ (2 * a) := by
  rw [Nat.card_congr (graphEquiv A q), Nat.card_prod, hq, h3q, ← mul_pow]
  congr 1
  ring

end Q473.Smith1127
