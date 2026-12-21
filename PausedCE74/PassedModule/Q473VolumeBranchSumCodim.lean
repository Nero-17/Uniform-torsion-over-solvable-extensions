import Mathlib
open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_branch_sum_codim {I : Type} [Fintype I] (r : ℕ)
    (q : Polynomial ℝ) (m : ℕ → ℕ) (e deg : I → ℕ)
    (A : ℕ → Type) [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    (V : I → ℕ → Type) [∀ i k, AddCommGroup (V i k)] [∀ i k, Module ℂ (V i k)]
    [∀ i k, FiniteDimensional ℂ (V i k)]
    (res : ∀ k i, A k →ₗ[ℂ] V i k)
    (branch : ∀ i, ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (V i k) : ℝ) =
        ((e i * deg i : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (A k) : ℝ) -
        (finrank ℂ (LinearMap.ker (LinearMap.pi (res k))) : ℝ) ≤
        ((∑ i, e i * deg i : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  classical
  have aux (s : Finset I) : ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, ((∑ i ∈ s, finrank ℂ (V i k) : ℕ) : ℝ) =
        ((∑ i ∈ s, e i * deg i : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨E, hE, hsum⟩ := ih
      obtain ⟨F, hF, hf⟩ := branch i
      refine ⟨F + E, lt_of_le_of_lt (degree_add_le _ _) (max_lt hF hE), ?_⟩
      filter_upwards [hsum, hf] with k hk hfk
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add, Nat.cast_add,
        hfk, hk, eval_add]
      ring
  obtain ⟨E, hE, hsum⟩ := aux Finset.univ
  refine ⟨E, hE, ?_⟩
  filter_upwards [hsum] with k hk
  rw [← hk, sub_le_iff_le_add]
  have h := (LinearMap.pi (res k)).finrank_range_add_finrank_ker
  have hle := (LinearMap.range (LinearMap.pi (res k))).finrank_le
  rw [Module.finrank_pi_fintype] at hle
  exact_mod_cast (h.symm.le.trans (Nat.add_le_add_right hle _))

#print axioms volume_branch_sum_codim
end Q473Plus.Cad
