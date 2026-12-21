import M01
import BracketDepth50

namespace Q473Plus.Lie.Grid.Model

variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem perturbed_words56 (L S : Set M) (c h : ℕ)
    (base : ∀ X ∈ L, (p : ℤ_[p]) ^ c • X ∈
      Submodule.span ℤ_[p] (bracketWords24 L 1))
    (approx : ∀ X ∈ bracketWords24 L h, ∃ Y ∈ S,
      Y - X ∈ Submodule.span ℤ_[p] S) :
    ∀ X ∈ L, (p : ℤ_[p]) ^ bracketDepth50 c h • X ∈ Submodule.span ℤ_[p] S := by
  have inc : Submodule.span ℤ_[p] (bracketWords24 L h) ≤ Submodule.span ℤ_[p] S := by
    apply Submodule.span_le.mpr
    intro X hx
    obtain ⟨Y, hy, herr⟩ := approx X hx
    change X ∈ Submodule.span ℤ_[p] S
    simpa only [sub_sub_cancel] using
      (Submodule.span ℤ_[p] S).sub_mem (Submodule.subset_span hy) herr
  exact fun X hx => inc (bracket_depth50 L c base h X hx)

theorem perturbed_errors56 {ι : Type} [Fintype ι] (r : ι → M)
    (L S : Set M) (c h : ℕ) (hr : ∀ i, r i ∈ L)
    (base : ∀ X ∈ L, (p : ℤ_[p]) ^ c • X ∈
      Submodule.span ℤ_[p] (bracketWords24 L 1))
    (approx : ∀ X ∈ bracketWords24 L h, ∃ Y ∈ S,
      Y - X ∈ Submodule.span ℤ_[p] S) :
    ∃ b : ℕ, ∀ a C D : ℕ, b + 1 + max C D ≤ a →
      ∀ x ∈ Submodule.span ℤ_[p] (Set.range r),
      ∀ y ∈ Submodule.span ℤ_[p] (Set.range r),
      ∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p]) ^ a • w) '' S),
        (p : ℤ_[p]) ^ (3 * a - C) • x + (p : ℤ_[p]) ^ (4 * a - D) • y =
          (p : ℤ_[p]) • z := by
  obtain ⟨b, hb⟩ := bracket_errors_from_previous54 r L S c (bracketDepth50 c h)
    hr base (perturbed_words56 L S c h base approx)
  refine ⟨b, ?_⟩
  intro a C D ha x hx y hy
  obtain ⟨⟨z, hz, ez⟩, ⟨w, hw, ew⟩⟩ := hb a C D ha x hx y hy
  refine ⟨z + w, Submodule.add_mem _ hz hw, ?_⟩
  rw [ez, ew, smul_add]

end Q473Plus.Lie.Grid.Model
