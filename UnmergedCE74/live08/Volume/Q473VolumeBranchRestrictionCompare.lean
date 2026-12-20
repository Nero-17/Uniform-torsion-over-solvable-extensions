import Q473VolumeBranchCompare
open Filter Topology Module
namespace Q473Plus.Cad

/-- The actual restriction image loses exactly its kernel rank at each layer. -/
theorem marked_branch_restriction_compare {C : Type} [Fintype C]
    (marked : Finset C) (e d : C → ℕ) (m : ℕ → ℕ)
    (V : ℕ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    [∀ k, FiniteDimensional ℂ (V k)]
    {A B : ℕ → C → Type}
    [∀ k i, AddCommGroup (A k i)] [∀ k i, Module ℂ (A k i)]
    [∀ k i, FiniteDimensional ℂ (A k i)]
    [∀ k i, AddCommGroup (B k i)] [∀ k i, Module ℂ (B k i)]
    (res : ∀ k i, A k i →ₗ[ℂ] B k i)
    (split : ∀ᶠ k in atTop, Nonempty (V k ≃ₗ[ℂ]
      (∀ i : ↥marked, ↥(LinearMap.range (res k i.val)))))
    (r : ℕ) (boundary : Polynomial ℝ) (loss : C → Polynomial ℝ)
    (small : ∀ i ∈ marked, (loss i).degree < (r : WithBot ℕ))
    (source : ∀ i ∈ marked, ∀ᶠ k in atTop, (finrank ℂ (A k i) : ℝ) =
      ((e i * d i : ℕ) : ℝ) * boundary.eval (m k : ℝ))
    (kernel : ∀ i ∈ marked, ∀ᶠ k in atTop,
      (finrank ℂ (LinearMap.ker (res k i)) : ℝ) = (loss i).eval (m k : ℝ)) :
    ∃ p : Polynomial ℝ,
      p.coeff r = ((∑ i ∈ marked, e i * d i : ℕ) : ℝ) * boundary.coeff r ∧
      (∀ᶠ k in atTop, (finrank ℂ (V k) : ℝ) = p.eval (m k : ℝ)) ∧
      (∑ i ∈ marked, -(loss i)).degree < (r : WithBot ℕ) := by
  classical
  have cmp := marked_branch_compare marked e d m V
    (fun k i => ↥(LinearMap.range (res k i))) split r boundary (fun i => -(loss i))
    (fun i hi => by simpa using small i hi) (by
      intro i hi
      filter_upwards [source i hi, kernel i hi] with k hs hk
      have hr := congrArg (fun n : ℕ => (n : ℝ)) (res k i).finrank_range_add_finrank_ker
      simp only [Nat.cast_add] at hr
      rw [Polynomial.eval_neg, ← hs, ← hk]
      linarith only [hr])
  refine ⟨Polynomial.C ((∑ i ∈ marked, e i * d i : ℕ) : ℝ) * boundary +
    ∑ i ∈ marked, -(loss i), ?_, ?_, cmp.1⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_degree_lt cmp.1, add_zero]
  · filter_upwards [cmp.2] with k hk
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hk

end Q473Plus.Cad

