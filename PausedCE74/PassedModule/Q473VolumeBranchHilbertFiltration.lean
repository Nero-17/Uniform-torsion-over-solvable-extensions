import Mathlib
open Module Filter
namespace Q473Plus.Cad

theorem volume_branch_hilbert_filtration
    (e deg r : ℕ) (m : ℕ → ℕ) (boundary : Polynomial ℝ) (err : ℕ → Polynomial ℝ)
    (F : ℕ → Type) [∀ k, AddCommGroup (F k)] [∀ k, Module ℂ (F k)]
    (low : ∀ j < e, (err j).degree < (r : WithBot ℕ))
    (filtration : ∀ᶠ k in atTop, ∃ v : ℕ → ℕ, v 0 = 0 ∧ v e = finrank ℂ (F k) ∧
      ∀ j < e, (v (j+1) : ℝ) = v j + ((deg : ℝ) * boundary.eval (m k : ℝ) +
        (err j).eval (m k : ℝ))) :
    (∑ j ∈ Finset.range e, err j).degree < (r : WithBot ℕ) ∧
    ∀ᶠ k in atTop, (finrank ℂ (F k) : ℝ) =
      ((e * deg : ℕ) : ℝ) * boundary.eval (m k : ℝ) +
        (∑ j ∈ Finset.range e, err j).eval (m k : ℝ) := by
  constructor
  · have aux : ∀ t ≤ e, (∑ j ∈ Finset.range t, err j).degree < (r : WithBot ℕ) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [Finset.sum_range_succ]
        exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
          (max_lt (ih (by omega)) (low t ht))
    exact aux e le_rfl
  filter_upwards [filtration] with k hk
  obtain ⟨v, hz, he, step⟩ := hk
  have aux : ∀ t ≤ e, (v t : ℝ) = ((t * deg : ℕ) : ℝ) * boundary.eval (m k : ℝ) +
      (∑ j ∈ Finset.range t, err j).eval (m k : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp [hz]
    | succ t ih =>
      intro ht
      rw [step t ht, ih (by omega), Finset.sum_range_succ, Polynomial.eval_add]
      push_cast
      ring
  rw [← he]
  exact aux e le_rfl

theorem volume_branch_exact_increment
    {V W L : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    (π : W →ₗ[ℂ] V) (onto : Function.Surjective π)
    (layer : LinearMap.ker π ≃ₗ[ℂ] L)
    (p : ℝ) (eval : (finrank ℂ L : ℝ) = p) :
    (finrank ℂ W : ℝ) = finrank ℂ V + p := by
  have h := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, layer.finrank_eq] at h
  rw [← eval]
  exact_mod_cast h.symm

end Q473Plus.Cad

