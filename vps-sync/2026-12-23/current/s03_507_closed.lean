import Mathlib

namespace Q473.CE74.Closed507
variable {p n : ℕ} [Fact p.Prime]

theorem coord (hn : 3 ≤ n) (i j : Fin n) (t : ℤ) (x : ℚ_[p]) :
    (x = 0 ∨ t ≤ (n : ℤ) * x.valuation + (j.val : ℤ) - (i.val : ℤ)) ↔
      ‖x‖ ^ n ≤ (p : ℝ) ^ ((j.val : ℤ) - (i.val : ℤ) - t) := by
  have hp : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  by_cases hx : x = 0
  · rw [hx, norm_zero, zero_pow (by omega : n ≠ 0)]
    exact iff_of_true (Or.inl rfl) (by positivity)
  rw [or_iff_right hx, Padic.norm_eq_zpow_neg_valuation hx,
    ← zpow_natCast, ← zpow_mul, zpow_le_zpow_iff_right₀ hp]
  rw [neg_mul, mul_comm x.valuation]
  omega

theorem closed (hn : 3 ≤ n) (t : ℤ) :
    IsClosed {X : Matrix (Fin n) (Fin n) ℚ_[p] | X.trace = 0 ∧
      ∀ i j : Fin n, X i j = 0 ∨
        t ≤ (n : ℤ) * (X i j).valuation + (j.val : ℤ) - (i.val : ℤ)} := by
  simp only [coord hn, Set.setOf_and, Set.setOf_forall]
  refine (isClosed_eq continuous_id.matrix_trace continuous_const).inter ?_
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le ((continuous_id.matrix_elem i j).norm.pow n) continuous_const

end Q473.CE74.Closed507
#print axioms Q473.CE74.Closed507.closed
