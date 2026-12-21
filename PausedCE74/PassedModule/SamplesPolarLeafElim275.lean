import Mathlib
namespace Q473Plus.Effect.Payload

open Polynomial in
theorem polarLeafElim275 {M : Type} [Field M] {a : ℕ}
    (P : (Fin a → M) → Prop) (hf : Finite {y // P y}) :
    ∃ f : Fin a → Polynomial M, (∀ i, f i ≠ 0) ∧
      ∀ y, P y → ∀ i, (f i).eval (y i) = 0 := by
  classical
  letI : Fintype {y // P y} := Fintype.ofFinite _
  refine ⟨fun i => ∏ y : {y // P y}, (X - C (y.val i)), ?_, ?_⟩
  · intro i
    exact Finset.prod_ne_zero_iff.mpr fun y _ => (monic_X_sub_C (y.val i)).ne_zero
  · intro y hy i
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨y,hy⟩ : {y // P y}))
    simp

#print axioms polarLeafElim275
end Q473Plus.Effect.Payload
