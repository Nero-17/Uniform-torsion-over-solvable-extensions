import Mathlib

namespace Q473.CE74.ExpDomain507
variable {p n : ℕ} [Fact p.Prime]

def domain (p n : ℕ) [Fact p.Prime] (t : ℤ) :
    Set (Matrix (Fin n) (Fin n) ℚ_[p]) :=
  {X | X.trace = 0 ∧ ∀ i j : Fin n,
    ‖X i j‖ ^ n ≤ (p : ℝ) ^ ((j.val : ℤ) - (i.val : ℤ) - t)}

theorem bound (hn : 3 ≤ n) {t : ℤ} (ht : 30 * (n : ℤ) ≤ t)
    {X : Matrix (Fin n) (Fin n) ℚ_[p]} (hx : X ∈ domain p n t)
    (i j : Fin n) : ‖X i j‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
  have hp : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  apply le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (by positivity)
  apply (hx.2 i j).trans
  rw [← zpow_natCast, ← zpow_mul]
  apply zpow_le_zpow_right₀ hp.le
  omega

theorem compact (hn : 3 ≤ n) {t : ℤ} (ht : 30 * (n : ℤ) ≤ t) :
    IsCompact (domain p n t) := by
  let B := Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-2 : ℤ))
  have hB : IsCompact B := isCompact_closedBall _ _
  have hrow : IsCompact {v : Fin n → ℚ_[p] | ∀ j, v j ∈ B} :=
    isCompact_pi_infinite (s := fun _ : Fin n => B) fun _ => hB
  have hbox : IsCompact {v : Fin n → Fin n → ℚ_[p] | ∀ i j, v i j ∈ B} :=
    isCompact_pi_infinite (s := fun _ : Fin n =>
      {v : Fin n → ℚ_[p] | ∀ j, v j ∈ B}) fun _ => hrow
  have hc : IsClosed (domain p n t) := by
    simp only [domain, Set.setOf_and, Set.setOf_forall]
    refine (isClosed_eq continuous_id.matrix_trace continuous_const).inter ?_
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ((continuous_id.matrix_elem i j).norm.pow n) continuous_const
  have hof : Continuous (Matrix.of : (Fin n → Fin n → ℚ_[p]) →
      Matrix (Fin n) (Fin n) ℚ_[p]) := continuous_matrix fun i j =>
    continuous_apply_apply i j
  apply (hbox.image hof).of_isClosed_subset hc
  intro X hx
  refine ⟨fun i j => X i j, ?_, rfl⟩
  intro i j
  simpa only [B, Metric.mem_closedBall, dist_zero_right] using bound hn ht hx i j

end Q473.CE74.ExpDomain507
