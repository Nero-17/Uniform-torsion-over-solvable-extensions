import Q473VolumeDiffIntersection

open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_branch_layer_error (r e deg : ℕ) (q : Polynomial ℝ)
    (P : ℕ → Polynomial ℝ) (start : P 0 = 0)
    (step : ∀ j < e, (P (j+1) - P j - C (deg : ℝ) * q).degree < (r : WithBot ℕ)) :
    (P e - C ((e * deg : ℕ) : ℝ) * q).degree < (r : WithBot ℕ) := by
  have aux (j : ℕ) (hj : j ≤ e) :
      (P j - C ((j * deg : ℕ) : ℝ) * q).degree < (r : WithBot ℕ) := by
    induction j with
    | zero => simp [start]
    | succ j ih =>
      have h : j < e := hj
      have eq : P (j+1) - C (((j+1) * deg : ℕ) : ℝ) * q =
          (P j - C ((j * deg : ℕ) : ℝ) * q) + (P (j+1) - P j - C (deg : ℝ) * q) := by
        rw [Nat.succ_mul, Nat.cast_add, map_add]
        ring
      rw [eq]
      exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (ih (Nat.le_of_lt h)) (step j h))
  exact aux e le_rfl

theorem volume_branch_terminal_intersection (r e deg : ℕ) (p : ℕ → Polynomial ℝ)
    (bound : ∀ i ≤ r, (p i).natDegree ≤ r - i)
    (chain : ∀ i < r, ∀ᶠ k : ℕ in atTop,
      (p i).eval ((k : ℝ)+1) - (p i).eval (k : ℝ) = (p (i+1)).eval ((k : ℝ)+1))
    {I : Type} [Fintype I] (R : I → Type) [∀ i, CommRing (R i)]
    [∀ i, Algebra ℂ (R i)] [∀ i, FiniteDimensional ℂ (R i)]
    (S : ℕ → Type) [∀ k, AddCommGroup (S k)] [∀ k, Module ℂ (S k)]
    (hilb : ∀ᶠ k : ℕ in atTop, (finrank ℂ (S k) : ℝ) = (p r).eval (k : ℝ))
    (split : ∀ᶠ k : ℕ in atTop, Nonempty (S k ≃ₗ[ℂ] (∀ i, R i)))
    (P : ℕ → Polynomial ℝ) (start : P 0 = 0)
    (step : ∀ j < e, (P (j+1) - P j - C (deg : ℝ) * p 0).degree < (r : WithBot ℕ)) :
    (r.factorial : ℝ) * (P e).coeff r =
      ((e * deg : ℕ) : ℝ) * ((∑ i, finrank ℂ (R i) : ℕ) : ℝ) := by
  have lead := volume_diff_intersection r p bound chain
    ((∑ i, finrank ℂ (R i) : ℕ) : ℝ) (by
      filter_upwards [hilb, split] with k hk hs
      obtain ⟨f⟩ := hs
      rw [← hk, f.finrank_eq, Module.finrank_pi_fintype])
  have h := coeff_eq_zero_of_degree_lt (volume_branch_layer_error r e deg (p 0) P start step)
  rw [coeff_sub, coeff_C_mul, sub_eq_zero] at h
  rw [h, ← lead]
  ring

#print axioms volume_branch_layer_error
#print axioms volume_branch_terminal_intersection
end Q473Plus.Cad
