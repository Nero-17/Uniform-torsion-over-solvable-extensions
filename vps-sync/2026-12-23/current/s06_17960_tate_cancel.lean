import Mathlib

namespace Q473.Tate17960

def T (G : Type*) [AddCommGroup G] (ℓ : ℕ) : AddSubgroup (ℕ → G) where
  carrier := {x | x 0 = 0 ∧ ∀ k, ℓ • x (k+1) = x k}
  zero_mem' := ⟨rfl, fun _ => smul_zero _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨by simp [hx.1, hy.1], fun k => by simp [smul_add, hx.2 k, hy.2 k]⟩
  neg_mem' := by
    intro x hx
    exact ⟨by simp [hx.1], fun k => by simp [smul_neg, hx.2 k]⟩

variable {G : Type*} [AddCommGroup G] {ℓ : ℕ}

theorem descend (x : T G ℓ) (k n : ℕ) :
    ℓ ^ n • x.val (k + n) = x.val k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, Nat.add_succ, x.property.2 (k + n), ih]

theorem cancel (n : ℕ) :
    Function.Injective (fun x : T G ℓ => ℓ ^ n • x) := by
  intro x y h
  apply Subtype.ext
  funext k
  have he := congrArg (fun z : T G ℓ => z.val (k + n)) h
  change ℓ ^ n • x.val (k + n) = ℓ ^ n • y.val (k + n) at he
  rwa [descend, descend] at he

end Q473.Tate17960
