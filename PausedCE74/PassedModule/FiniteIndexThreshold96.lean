import CombinedIndex94
import CommIndex90
import CommDepth94
import PairError69
import IndexReturn68
import CommLog73
import ExpLift73
import LogsActual
namespace Q473Plus.Lie.Grid.Model
open Matrix NormedSpace Q473Plus.Lie.Nearby
open scoped commutatorElement Matrix.Norms.Operator
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem finite_index_threshold96 {G : Type*} [Group G] {ι : Type} [Fintype ι]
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
    ∀ (H : ℕ) (lower : Fin (H+1) → ℕ), ∃ A : ℕ, ∀ h : Fin (H+1), lower h ≤ A ∧
      (∀ x : Fin d → ℤ_[p], (∀ g : D h.val, (τ g.val).val *ᵥ x = x) → x = 0) ∧
      ∀ a : ℕ, A ≤ a →

      ∀ ℓ : Mˣ → M, ℓ 1 = 0 →
      (∀ g ∈ (D h.val).map τ, ∃ b : M, ℓ g = (p : ℤ_[p])^2 • b) →
      (∀ g ∈ (D h.val).map τ, exp (qpMatrix66 p d (ℓ g)) = qpMatrix66 p d g.val) →
      Submodule.span ℚ_[p] (j '' (actualLogLattice (qpMatrix66 p d) ((D h.val).map τ) : Set M)) ≤ T →
      ∀ u v : G, u ∈ D h.val → v ∈ D h.val →
      (∃ X, ℓ (τ u) = (p : ℤ_[p])^a • X) →
      (∃ Y, ℓ (τ v) = (p : ℤ_[p])^a • Y) →
      ∀ w : List G, (∀ g ∈ w, g ∈ D h.val ∧ ∃ x, ℓ (τ g) = (p : ℤ_[p])^(2*a) • x) →
      ∃ z ∈ matrixBracketSpan52 ((fun x : M => (p : ℤ_[p])^a • x) '' bracketWords24 L h.val),
        (ℓ (τ (u*v*u⁻¹*v⁻¹)) - (ℓ (τ u) * ℓ (τ v) - ℓ (τ v) * ℓ (τ u))) +
          (ℓ (τ w.prod) - (w.map (fun g => ℓ (τ g))).sum) = (p : ℤ_[p]) • z := by
  intro H lower
  obtain ⟨c,hc⟩ := combined_index94 τ D step r L gen clear base none j T closed s index
  refine ⟨max (Finset.univ.sup lower) (c * (2^(H+1) - 1) + s + 2), ?_⟩
  intro h
  have hrow := hc H h.val (Nat.le_of_lt_succ h.isLt)
  refine ⟨le_trans (Finset.le_sup (f := lower) (Finset.mem_univ h)) (le_max_left _ _),
    hrow.1, ?_⟩
  intro a ha
  exact hrow.2 a (le_trans (le_max_right _ _) ha)

end Q473Plus.Lie.Grid.Model
