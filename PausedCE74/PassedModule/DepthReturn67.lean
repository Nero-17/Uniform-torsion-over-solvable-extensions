import DepthBound66
namespace Q473Plus.Lie.Grid.Model
open Matrix
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem image_depth_return67 {G : Type*} [Group G] {ι : Type} [Fintype ι]
    (τ : G →* Mˣ) (D : ℕ → Subgroup G)
    (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    (r : ι → M) (L : Set M) (gen : L = ↑(Submodule.span ℤ_[p] (Set.range r)))
    (clear : ∀ i, ∃ n : ℕ, (p : ℤ_[p])^n • r i ∈ matrixBracketSpan52 L)
    (base : ∀ X ∈ L, normalizedFamily24 ((D 0).map τ) X)
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0) :
    ∃ c : ℕ, ∀ H h : ℕ, h ≤ H → (∀ x : Fin d → ℤ_[p], (∀ a : D h, (τ a.val).val *ᵥ x = x) → x = 0) ∧
      ∀ a : ℕ, c * (2^(H+1) - 1) + 2 ≤ a →
        ∀ U V : M,
        (∃ X ∈ Submodule.span ℤ_[p] (Set.range r), U = (p : ℤ_[p])^(3*a-1) • X) →
        (∃ Y ∈ Submodule.span ℤ_[p] (Set.range r), V = (p : ℤ_[p])^(4*a-1) • Y) →
        ∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p])^a • w) '' bracketWords24 L h),
          U + V = (p : ℤ_[p]) • z := by
  obtain ⟨c,hc⟩ := image_finite_depth66 τ D step r L gen clear base none
  refine ⟨c, ?_⟩
  intro H h hh
  refine ⟨(hc H h hh).1, ?_⟩
  intro a ha U V hU hV
  obtain ⟨X,hX,rfl⟩ := hU
  obtain ⟨Y,hY,rfl⟩ := hV
  obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := (hc H h hh).2 a 1 1 (by omega) X hX Y hY
  refine ⟨u + v, ?_, ?_⟩
  · exact Submodule.add_mem _ hu hv
  · rw [eu, ev, smul_add]

end Q473Plus.Lie.Grid.Model
