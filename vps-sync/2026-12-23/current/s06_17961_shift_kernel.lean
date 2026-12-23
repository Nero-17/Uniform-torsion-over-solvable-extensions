import Mathlib

namespace Q473.S06.ShiftKernel

variable (G : Type*) [AddCommGroup G] (ℓ : ℕ)

def T : AddSubgroup (ℕ → G) where
  carrier := {x | x 0 = 0 ∧ ∀ k, ℓ • x (k + 1) = x k}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x + y) 0 = 0 ∧ ∀ k, ℓ • (x + y) (k + 1) = (x + y) k
    exact ⟨by simp [hx.1, hy.1], fun k => by
      simp only [Pi.add_apply, smul_add, hx.2 k, hy.2 k]⟩
  neg_mem' := by
    intro x hx
    change (-x) 0 = 0 ∧ ∀ k, ℓ • (-x) (k + 1) = (-x) k
    exact ⟨by simp [hx.1], fun k => by
      simp only [Pi.neg_apply, smul_neg, hx.2 k]⟩

variable {G ℓ}

def coord (k : ℕ) : T G ℓ →+ G where
  toFun x := x.val k
  map_zero' := rfl
  map_add' _ _ := rfl

theorem iterate (x : T G ℓ) (k n : ℕ) :
    ℓ ^ n • x.val (k + n) = x.val k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, Nat.add_succ, x.property.2 (k + n)]
    exact ih

theorem shift_kernel (x : T G ℓ) (n : ℕ) :
    x.val n = 0 ↔ ∃ y : T G ℓ, ℓ ^ n • y = x := by
  constructor
  · intro hx
    let y : T G ℓ := ⟨fun k => x.val (k + n), by
      refine ⟨by simpa using hx, fun k => ?_⟩
      change ℓ • x.val (k + 1 + n) = x.val (k + n)
      rw [Nat.add_right_comm k 1 n]
      exact x.property.2 (k + n)⟩
    refine ⟨y, Subtype.ext ?_⟩
    funext k
    change coord k (ℓ ^ n • y) = coord k x
    rw [map_nsmul]
    exact iterate x k n
  · rintro ⟨y, rfl⟩
    change coord n (ℓ ^ n • y) = 0
    rw [map_nsmul]
    change ℓ ^ n • y.val n = 0
    simpa only [Nat.zero_add, y.property.1] using iterate y 0 n

end Q473.S06.ShiftKernel
