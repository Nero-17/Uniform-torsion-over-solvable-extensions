import BracketClear39
import DerivedFamily24

namespace Q473Plus.Lie.Grid.Model
open Matrix
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

def bracketDepth50 (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => c + 2 * bracketDepth50 c h

theorem bracket_depth50 (L : Set M) (c : ℕ)
    (base : ∀ X ∈ L, (p : ℤ_[p])^c • X ∈ Submodule.span ℤ_[p] (bracketWords24 L 1)) :
    ∀ h, ∀ X ∈ L, (p : ℤ_[p])^(bracketDepth50 c h) • X ∈
      Submodule.span ℤ_[p] (bracketWords24 L h) := by
  intro h
  induction h with
  | zero =>
    intro X hx
    rw [bracketDepth50, pow_zero, one_smul, bracketWords24]
    exact Submodule.subset_span hx
  | succ h ih =>
    simp only [bracketDepth50]
    refine bracket_step39 L (bracketWords24 L h) (bracketWords24 L (h+1))
      c (bracketDepth50 c h) base ih ?_
    intro X hx Y hy
    rw [bracketWords24]
    exact ⟨X,hx,Y,hy,rfl⟩

theorem bracket_fixed_zero50 {ι : Type} [Fintype ι] (r : ι → M)
    (L : Set M) (gen : L = ↑(Submodule.span ℤ_[p] (Set.range r)))
    (clear : ∀ i, ∃ n : ℕ, (p : ℤ_[p])^n • r i ∈
      Submodule.span ℤ_[p] (bracketWords24 L 1))
    (D : ℕ → Subgroup Mˣ)
    (step : ∀ n, D (n+1) = (⁅D n, D n⁆ : Subgroup Mˣ).topologicalClosure)
    (base : ∀ X ∈ L, normalizedFamily24 (D 0) X)
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0)
    (h : ℕ) (x : Fin d → ℤ_[p]) (fixed : ∀ u ∈ D h, u.val *ᵥ x = x) :
    x = 0 := by
  obtain ⟨c,hc⟩ := bracket_clear39 r _ clear
  have first : ∀ X ∈ L, (p : ℤ_[p])^c • X ∈
      Submodule.span ℤ_[p] (bracketWords24 L 1) := by
    intro X hx
    rw [gen] at hx
    exact hc X hx
  exact derived_span_zero24 (D h) (bracketWords24 L h) L
    (derived_family24 D step L base h)
    (fun X hx => ⟨bracketDepth50 c h, bracket_depth50 L c first h X hx⟩) none x fixed

end Q473Plus.Lie.Grid.Model
