import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarLeafUnion284 {M : Type*} [Field M] {n a : ℕ}
    (P : Fin n → (Fin a → M) → Prop) (f : Fin n → Fin a → Polynomial M)
    (ne : ∀ j i, f j i ≠ 0)
    (vanish : ∀ j y, P j y → ∀ i, Polynomial.eval (y i) (f j i) = 0) :
    (∀ i, (∏ j, f j i) ≠ 0) ∧
    (∀ y, (∃ j, P j y) → ∀ i, Polynomial.eval (y i) (∏ j, f j i) = 0) := by
  classical
  constructor
  · intro i
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => ne j i)
  · intro y hy i
    obtain ⟨j, hj⟩ := hy
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact vanish j y hj i

#print axioms polarLeafUnion284
end Q473Plus.Effect.Payload
