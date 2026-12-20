import Mathlib

namespace Q473Plus.Lie.Sharp

theorem elementary_unit {R : Type} [CommRing R] {m : ℕ} (p : R) (r : ℕ)
    (i j : Fin m) (h : i ≠ j) :
    ∃ g : (Matrix (Fin m) (Fin m) R)ˣ, g.val = 1 + p^r • Matrix.single i j 1 := by
  let X : Matrix (Fin m) (Fin m) R := p^r • Matrix.single i j 1
  have sq : X * X = 0 := by
    ext a b
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = j
    · subst k
      simp [X, Matrix.single_apply, h, Ne.symm h]
    · simp [X, Matrix.single_apply, hk, Ne.symm hk]
  refine ⟨⟨1 + X, 1 - X, ?_, ?_⟩, rfl⟩
  · rw [add_mul, one_mul, mul_sub, mul_one, sq, sub_zero, sub_add_cancel]
  · rw [sub_mul, one_mul, mul_add, mul_one, sq, add_zero, add_sub_cancel_right]

end Q473Plus.Lie.Sharp
