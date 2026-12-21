import Mathlib
open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_branch_section_sum (r e deg : ℕ) (q : Polynomial ℝ)
    (m : ℕ → ℕ) (V : ℕ → ℕ → Type)
    [∀ j k, AddCommGroup (V j k)] [∀ j k, Module ℂ (V j k)]
    (empty : ∀ᶠ k in atTop, finrank ℂ (V 0 k) = 0)
    (err : ℕ → Polynomial ℝ) (low : ∀ j < e, (err j).degree < (r : WithBot ℕ))
    (jump : ∀ j < e, ∀ᶠ k in atTop,
      (finrank ℂ (V (j+1) k) : ℝ) - (finrank ℂ (V j k) : ℝ) =
        (deg : ℝ) * q.eval (m k : ℝ) + (err j).eval (m k : ℝ)) :
    ∃ error : Polynomial ℝ, error.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (V e k) : ℝ) =
        ((e * deg : ℕ) : ℝ) * q.eval (m k : ℝ) + error.eval (m k : ℝ) := by
  have aux (j : ℕ) (hj : j ≤ e) :
      ∃ error : Polynomial ℝ, error.degree < (r : WithBot ℕ) ∧
        ∀ᶠ k in atTop, (finrank ℂ (V j k) : ℝ) =
          ((j * deg : ℕ) : ℝ) * q.eval (m k : ℝ) + error.eval (m k : ℝ) := by
    induction j with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      filter_upwards [empty] with k hk
      simp [hk]
    | succ j ih =>
      have h : j < e := hj
      obtain ⟨E, hE, heq⟩ := ih (Nat.le_of_lt h)
      refine ⟨E + err j, lt_of_le_of_lt (degree_add_le _ _) (max_lt hE (low j h)), ?_⟩
      filter_upwards [heq, jump j h] with k hk hstep
      rw [Nat.succ_mul, Nat.cast_add, eval_add]
      rw [hk] at hstep
      linarith
  exact aux e le_rfl

#print axioms volume_branch_section_sum
end Q473Plus.Cad
