import Q473VolumeBranchRestrictionCompare
open Filter Topology Module
namespace Q473Plus.Cad
theorem marked_branch_filtered_kernel_compare {C : Type} [Fintype C]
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
    (r : ℕ) (boundary : Polynomial ℝ)
    (source : ∀ i ∈ marked, ∀ᶠ k in atTop, (finrank ℂ (A k i) : ℝ) =
      ((e i * d i : ℕ) : ℝ) * boundary.eval (m k : ℝ))
    (length : C → ℕ)
    (L : ∀ k i, ℕ → Submodule ℂ (A k i))
    (start : ∀ k i, L k i 0 = ⊥)
    (finish : ∀ k i, L k i (length i) = LinearMap.ker (res k i))
    (nested : ∀ k i j, j < length i → L k i j ≤ L k i (j+1))
    (piece : C → ℕ → Polynomial ℝ) (dim : C → ℕ → WithBot ℕ)
    (support : ∀ i ∈ marked, ∀ j < length i, dim i j < (r : WithBot ℕ))
    (degree : ∀ i ∈ marked, ∀ j < length i, (piece i j).degree ≤ dim i j)
    (graded : ∀ i ∈ marked, ∀ j < length i, ∀ᶠ k in atTop,
      ((finrank ℂ (L k i (j+1)) - finrank ℂ (L k i j) : ℕ) : ℝ) =
        (piece i j).eval (m k : ℝ)) :
    ∃ p : Polynomial ℝ,
      p.coeff r = ((∑ i ∈ marked, e i * d i : ℕ) : ℝ) * boundary.coeff r ∧
      (∀ᶠ k in atTop, (finrank ℂ (V k) : ℝ) = p.eval (m k : ℝ)) ∧
      (∑ i ∈ marked, -(∑ j ∈ Finset.range (length i), piece i j)).degree <
        (r : WithBot ℕ) := by
  classical
  have aux (i : C) (hi : i ∈ marked) (n : ℕ) (hn : n ≤ length i) :
      (∑ j ∈ Finset.range n, piece i j).degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (L k i n) : ℝ) =
        (∑ j ∈ Finset.range n, piece i j).eval (m k : ℝ) := by
    induction n with
    | zero =>
      constructor
      · simp
      · exact Eventually.of_forall fun k => by simp [start]
    | succ n ih =>
      have hlt : n < length i := hn
      obtain ⟨hd, hv⟩ := ih (Nat.le_of_lt hlt)
      rw [Finset.sum_range_succ]
      constructor
      · exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
          (max_lt hd (lt_of_le_of_lt (degree i hi n hlt) (support i hi n hlt)))
      · filter_upwards [hv, graded i hi n hlt] with k hk hg
        have hle := Submodule.finrank_mono (nested k i n hlt)
        rw [Nat.cast_sub hle] at hg
        rw [Polynomial.eval_add, ← hk, ← hg]
        ring
  apply marked_branch_restriction_compare marked e d m V res split r boundary
    (fun i => ∑ j ∈ Finset.range (length i), piece i j)
    (fun i hi => (aux i hi _ le_rfl).1) source
  intro i hi
  filter_upwards [(aux i hi _ le_rfl).2] with k hk
  rw [finish k i] at hk
  exact hk

end Q473Plus.Cad
