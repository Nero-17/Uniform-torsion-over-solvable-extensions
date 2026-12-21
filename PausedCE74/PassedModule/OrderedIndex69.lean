import IndexReturn68
import OrderedDepth67

namespace Q473Plus.Lie.Grid.Model
open Matrix
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem ordered_index69 {G : Type*} [Group G] {ι : Type} [Fintype ι]
    (τ : G →* Mˣ) (D : ℕ → Subgroup G)
    (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    (r : ι → M) (L : Set M) (gen : L = ↑(Submodule.span ℤ_[p] (Set.range r)))
    (clear : ∀ i, ∃ n : ℕ, (p : ℤ_[p])^n • r i ∈ matrixBracketSpan52 L)
    (base : ∀ X ∈ L, normalizedFamily24 ((D 0).map τ) X)
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0)
    (j : M →ₐ[ℤ_[p]] Matrix (Fin d) (Fin d) ℚ_[p])
    (T : Submodule ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]))
    (closed : ∀ x ∈ T, ∀ y ∈ T, x*y-y*x ∈ T)
    (s : ℕ)
    (index : Nat.card (((T.restrictScalars ℤ_[p]).comap j.toLinearMap) ⧸
      (Submodule.span ℤ_[p] (Set.range r)).comap
        ((T.restrictScalars ℤ_[p]).comap j.toLinearMap).subtype) = p ^ s) :
    ∃ c : ℕ, ∀ H h : ℕ, h ≤ H →
      (∀ x : Fin d → ℤ_[p], (∀ g : D h, (τ g.val).val *ᵥ x = x) → x = 0) ∧
      ∀ a : ℕ, c * (2^(H+1) - 1) + s + 2 ≤ a →
      ∀ ℓ : G → M, (∀ g ∈ D h, j (ℓ g) ∈ T) →
      ∀ u v : G, u ∈ D h → v ∈ D h →
      ℓ 1 = 0 →
      (∀ x ∈ D h, ∀ y ∈ D h, (∃ z, ℓ x = (p : ℤ_[p])^(2*a) • z) →
        (∃ z, ℓ y = (p : ℤ_[p])^(2*a) • z) →
        ∃ z, ℓ (x*y) - (ℓ x + ℓ y) = (p : ℤ_[p])^(4*a-1) • z) →
      ∀ w : List G, (∀ g ∈ w, g ∈ D h ∧ ∃ x, ℓ g = (p : ℤ_[p])^(2*a) • x) →
      ∀ U : M, U = ℓ (u*v*u⁻¹*v⁻¹) - (ℓ u * ℓ v - ℓ v * ℓ u) →
      (∃ X, U = (p : ℤ_[p])^(3*a-1) • X) →
      ∃ z ∈ matrixBracketSpan52 ((fun x : M => (p : ℤ_[p])^a • x) '' bracketWords24 L h),
        U + (ℓ w.prod - (w.map ℓ).sum) = (p : ℤ_[p]) • z := by
  obtain ⟨c,hc⟩ := index_return68 τ D step r L gen clear base none j T closed s index
  refine ⟨c, ?_⟩
  intro H h hh
  refine ⟨(hc H h hh).1, ?_⟩
  intro a ha ℓ logs u v hu hv h1 pair w hw U eU dU
  exact (hc H h hh).2 a ha ℓ logs u v hu hv w (fun g hg => (hw g hg).1)
    U (ℓ w.prod - (w.map ℓ).sum) eU rfl dU
    (ordered_depth67 (p : ℤ_[p]) a (D h) ℓ h1 pair w hw).2

end Q473Plus.Lie.Grid.Model
