import DepthReturn67
import LogErrors66

namespace Q473Plus.Lie.Grid.Model
open Matrix
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem index_threshold68 (b s a : ℕ) :
    (2*a+b+1 ≤ 3*a-1-s ∧ 2*a+b+1 ≤ 4*a-1-s) ↔ b+s+2 ≤ a := by
  omega

theorem index_return68 {G : Type*} [Group G] {ι : Type} [Fintype ι]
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
      ∀ w : List G, (∀ g ∈ w, g ∈ D h) →
      ∀ U V : M, U = ℓ (u*v*u⁻¹*v⁻¹) - (ℓ u * ℓ v - ℓ v * ℓ u) →
      V = ℓ w.prod - (w.map ℓ).sum →
      (∃ X, U = (p : ℤ_[p])^(3*a-1) • X) →
      (∃ Y, V = (p : ℤ_[p])^(4*a-1) • Y) →
      ∃ z ∈ matrixBracketSpan52 ((fun x : M => (p : ℤ_[p])^a • x) '' bracketWords24 L h),
        U + V = (p : ℤ_[p]) • z := by
  obtain ⟨c,hc⟩ := image_finite_depth66 τ D step r L gen clear base none
  refine ⟨c, ?_⟩
  intro H h hh
  refine ⟨(hc H h hh).1, ?_⟩
  intro a ha ℓ logs u v hu hv w hw U V eU eV dU dV
  obtain ⟨X,hX,fX⟩ := (log_errors66 j T closed (D h) ℓ logs u v hu hv w hw U
    (Or.inl eU)).2.2 _ s (3*a-1-s) index (by
      rw [show 3*a-1-s+s = 3*a-1 by omega]
      exact dU)
  obtain ⟨Y,hY,fY⟩ := (log_errors66 j T closed (D h) ℓ logs u v hu hv w hw V
    (Or.inr eV)).2.2 _ s (4*a-1-s) index (by
      rw [show 4*a-1-s+s = 4*a-1 by omega]
      exact dV)
  obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ :=
    (hc H h hh).2 a (1+s) (1+s) (by omega) X hX Y hY
  rw [Nat.sub_sub] at fX fY
  refine ⟨x+y, Submodule.add_mem _ hx hy, ?_⟩
  rw [fX, fY, ex, ey, smul_add]

end Q473Plus.Lie.Grid.Model
