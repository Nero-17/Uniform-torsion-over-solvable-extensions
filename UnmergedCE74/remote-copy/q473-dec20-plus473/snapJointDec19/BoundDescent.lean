import ExactJoinTerminal19Curve

namespace Q473Plus.Lie

theorem bound53_affine_two_descent {K : Type*} [Field K] [CharZero K]
    (x y : K) (eqn : y^2 = x^3 - 4*x^2 + 3*x) (neg : y = -y) :
    ∃ a : ℚ, (a = 0 ∨ a = 1 ∨ a = 3) ∧ algebraMap ℚ K a = x ∧ y = 0 := by
  have hy : y = 0 := by
    have h : (2 : K) * y = 0 := by linear_combination neg
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  rw [hy, zero_pow (by decide : 2 ≠ 0)] at eqn
  rcases (terminal19_curve_roots x).mp eqn.symm with h | h | h
  · exact ⟨0, Or.inl rfl, by rw [map_zero, h], hy⟩
  · exact ⟨1, Or.inr (Or.inl rfl), by rw [map_one, h], hy⟩
  · exact ⟨3, Or.inr (Or.inr rfl), by rw [h]; norm_num, hy⟩

end Q473Plus.Lie
