import OrderedIndex69
import IndexReturn68
import PairError69

namespace Q473Plus.Lie.Grid.Model
open Matrix
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem pair_ordered_index90 {E : Type*} [NormedRing E] [NormedAlgebra ℚ_[p] E] [CompleteSpace E] {G : Type*} [Group G] {ι : Type} [Fintype ι]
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
      ∀ (f : M →+* E), Continuous f → Function.Injective f →
      ∀ ℓ : Mˣ → M, (∀ g ∈ (D h).map τ, j (ℓ g) ∈ T) →
      (∀ g ∈ (D h).map τ, ∃ x : M, ℓ g = (p : ℤ_[p])^2 • x) →
      (∀ g ∈ (D h).map τ, NormedSpace.exp (f (ℓ g)) = f (g : M)) →
      ℓ 1 = 0 → ∀ u v : G, u ∈ D h → v ∈ D h →
      ∀ w : List G, (∀ g ∈ w, g ∈ D h ∧ ∃ x, ℓ (τ g) = (p : ℤ_[p])^(2*a) • x) →
      ∀ U : M, U = ℓ (τ (u*v*u⁻¹*v⁻¹)) - (ℓ (τ u) * ℓ (τ v) - ℓ (τ v) * ℓ (τ u)) →
      (∃ X, U = (p : ℤ_[p])^(3*a-1) • X) →
      ∃ z ∈ matrixBracketSpan52 ((fun x : M => (p : ℤ_[p])^a • x) '' bracketWords24 L h),
        U + (ℓ (τ w.prod) - (w.map (fun g => ℓ (τ g))).sum) = (p : ℤ_[p]) • z := by
  obtain ⟨c,hc⟩ := ordered_index69 τ D step r L gen clear base none j T closed s index
  refine ⟨c, ?_⟩
  intro H h hh
  refine ⟨(hc H h hh).1, ?_⟩
  intro a ha f cont inj ℓ logs deep inv h1 u v hu hv w hw U hU dU
  have mem (g : G) (hg : g ∈ D h) : τ g ∈ (D h).map τ := ⟨g,hg,rfl⟩
  refine (hc H h hh).2 a ha (fun g => ℓ (τ g)) (fun g hg => logs _ (mem g hg))
    u v hu hv (by simpa only [map_one] using h1) ?_ w hw U hU dU
  intro x hx y hy dx dy
  simpa only [map_mul] using
    pair_error69 f cont inj ((D h).map τ) ℓ deep inv a (by omega)
      (τ x) (mem x hx) (τ y) (mem y hy) dx dy

end Q473Plus.Lie.Grid.Model
