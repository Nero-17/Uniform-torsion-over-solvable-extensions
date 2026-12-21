import Q473VolumeTaggedRayUpper
open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_nonsurjective_branch_upper
    (e d r : ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ) (err : ℕ → Polynomial ℝ)
    (V : ℕ → ℕ → Type) [∀ k j, AddCommGroup (V k j)] [∀ k j, Module ℂ (V k j)]
    [∀ k j, FiniteDimensional ℂ (V k j)]
    (zero : ∀ᶠ k in atTop, finrank ℂ (V k 0) = 0)
    (low : ∀ j < e, (err j).degree < (r : WithBot ℕ))
    (layer : ∀ j < e, ∀ᶠ k in atTop, ∃ π : V k (j+1) →ₗ[ℂ] V k j,
      (finrank ℂ (LinearMap.ker π) : ℝ) ≤
        (d : ℝ) * q.eval (m k : ℝ) + (err j).eval (m k : ℝ)) :
    (∑ j ∈ Finset.range e, err j).degree < (r : WithBot ℕ) ∧
    ∀ᶠ k in atTop, (finrank ℂ (V k e) : ℝ) ≤
      (e : ℝ) * d * q.eval (m k : ℝ) + (∑ j ∈ Finset.range e, err j).eval (m k : ℝ) := by
  have aux : ∀ t ≤ e, (∑ j ∈ Finset.range t, err j).degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (V k t) : ℝ) ≤
        (t : ℝ) * d * q.eval (m k : ℝ) + (∑ j ∈ Finset.range t, err j).eval (m k : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      constructor
      · simp
      · filter_upwards [zero] with k hk
        simp [hk]
    | succ t ih =>
      intro ht
      obtain ⟨hd, hu⟩ := ih (by omega)
      rw [Finset.sum_range_succ]
      refine ⟨lt_of_le_of_lt (degree_add_le _ _) (max_lt hd (low t ht)), ?_⟩
      filter_upwards [hu, layer t ht] with k hk hl
      obtain ⟨π, cost⟩ := hl
      have hr : (finrank ℂ (V k (t+1)) : ℝ) ≤
          finrank ℂ (V k t) + (finrank ℂ (LinearMap.ker π) : ℝ) := by
        have h := π.finrank_range_add_finrank_ker
        have h' := (LinearMap.range π).finrank_le
        exact_mod_cast (show finrank ℂ (V k (t+1)) ≤
          finrank ℂ (V k t) + finrank ℂ (LinearMap.ker π) by omega)
      rw [Polynomial.eval_add, Nat.cast_succ]
      linarith only [hr, hk, cost]
  exact aux e le_rfl
end Q473Plus.Cad
