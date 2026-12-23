import Mathlib

namespace Q473.CE74.R184D

theorem upper_pair_b (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (g : ℕ) (e : ℕ → ℕ) {T : Type*} (A : S → Type*)
    (f : T ↪ ((p : S) → A p))
    (j : ∀ p : S, A p ↪ (Fin (2 * g) → ZMod (p.val ^ e p.val))) :
    Finite T ∧ Nat.card T ≤ ∏ p : S, p.val ^ (2 * g * e p.val) := by
  classical
  letI nz : ∀ p : S, NeZero (p.val ^ e p.val) :=
    fun p => ⟨pow_ne_zero _ (hp p.val p.property).ne_zero⟩
  let F : T → ((p : S) → Fin (2 * g) → ZMod (p.val ^ e p.val)) :=
    fun x p => j p (f x p)
  have hF : Function.Injective F := by
    intro x y h
    apply f.injective
    funext p
    exact (j p).injective (congrFun h p)
  letI : Finite T := Finite.of_injective F hF
  refine ⟨inferInstance, ?_⟩
  letI : Fintype T := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective F hF).trans_eq ?_
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro p _
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, Nat.mul_comm (e p.val)]

end Q473.CE74.R184D
