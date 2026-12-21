import L01
import BracketDepth50
import ImageFamily50

namespace Q473Plus.Lie.Grid.Model
open Matrix
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem words_span53 (L : Set M) (h : ℕ) :
    matrixBracketSpan52 (bracketWords24 L h) =
      Submodule.span ℤ_[p] (bracketWords24 L (h+1)) := by
  unfold matrixBracketSpan52
  rw [bracketWords24 L (h+1)]
  congr 1
  ext z
  constructor
  · rintro ⟨a,ha,b,hb,e⟩
    exact ⟨a,ha,b,hb,e.symm⟩
  · rintro ⟨a,ha,b,hb,e⟩
    exact ⟨a,ha,b,hb,e.symm⟩

theorem image_depth53 {G : Type*} [Group G] {ι : Type} [Fintype ι]
    (τ : G →* Mˣ) (D : ℕ → Subgroup G)
    (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    (r : ι → M) (L : Set M) (gen : L = ↑(Submodule.span ℤ_[p] (Set.range r)))
    (clear : ∀ i, ∃ n : ℕ, (p : ℤ_[p])^n • r i ∈ matrixBracketSpan52 L)
    (base : ∀ X ∈ L, normalizedFamily24 ((D 0).map τ) X)
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0) :
    ∀ h : ℕ, (∀ x : Fin d → ℤ_[p], (∀ a : D h, (τ a.val).val *ᵥ x = x) → x = 0) ∧
      ∃ b : ℕ, ∀ a C E : ℕ, b + 1 + max C E ≤ a →
        ∀ X ∈ Submodule.span ℤ_[p] (Set.range r),
        ∀ Y ∈ Submodule.span ℤ_[p] (Set.range r),
        (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p])^a • w) '' bracketWords24 L h),
          (p : ℤ_[p])^(3*a-C) • X = (p : ℤ_[p]) • z) ∧
        (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p])^a • w) '' bracketWords24 L h),
          (p : ℤ_[p])^(4*a-E) • Y = (p : ℤ_[p]) • z) := by
  obtain ⟨c,hc⟩ := bracket_clear39 r _ clear
  have first : ∀ X ∈ L, (p : ℤ_[p])^c • X ∈
      Submodule.span ℤ_[p] (bracketWords24 L 1) := by
    intro X hx
    rw [gen] at hx
    rw [← words_span53 L 0]
    exact hc X hx
  have depth := bracket_depth50 L c first
  intro h
  constructor
  · intro x fixed
    apply derived_span_zero24 ((D h).map τ) (bracketWords24 L h) L
      (image_family50 τ D step L base h)
      (fun X hx => ⟨bracketDepth50 c h, depth h X hx⟩) none x
    rintro u ⟨a,ha,rfl⟩
    exact fixed ⟨a,ha⟩
  · apply scaled_bracket_errors52 r (bracketWords24 L h)
    intro i
    refine ⟨bracketDepth50 c (h+1), ?_⟩
    rw [words_span53]
    apply depth (h+1)
    rw [gen]
    exact Submodule.subset_span ⟨i,rfl⟩

end Q473Plus.Lie.Grid.Model
