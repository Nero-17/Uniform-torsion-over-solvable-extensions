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

theorem combined_index94 {G : Type*} [Group G] {ι : Type} [Fintype ι]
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

      ∀ ℓ : Mˣ → M, ℓ 1 = 0 →
      (∀ g ∈ (D h).map τ, ∃ b : M, ℓ g = (p : ℤ_[p])^2 • b) →
      (∀ g ∈ (D h).map τ, exp (qpMatrix66 p d (ℓ g)) = qpMatrix66 p d g.val) →
      Submodule.span ℚ_[p] (j '' (actualLogLattice (qpMatrix66 p d) ((D h).map τ) : Set M)) ≤ T →
      ∀ u v : G, u ∈ D h → v ∈ D h →
      (∃ X, ℓ (τ u) = (p : ℤ_[p])^a • X) →
      (∃ Y, ℓ (τ v) = (p : ℤ_[p])^a • Y) →
      ∀ w : List G, (∀ g ∈ w, g ∈ D h ∧ ∃ x, ℓ (τ g) = (p : ℤ_[p])^(2*a) • x) →
      ∃ z ∈ matrixBracketSpan52 ((fun x : M => (p : ℤ_[p])^a • x) '' bracketWords24 L h),
        (ℓ (τ (u*v*u⁻¹*v⁻¹)) - (ℓ (τ u) * ℓ (τ v) - ℓ (τ v) * ℓ (τ u))) +
          (ℓ (τ w.prod) - (w.map (fun g => ℓ (τ g))).sum) = (p : ℤ_[p]) • z := by
  obtain ⟨c,hc⟩ := comm_index90 τ D step r L gen clear base none j T closed s index
  refine ⟨c, ?_⟩
  intro H h hh
  refine ⟨(hc H h hh).1, ?_⟩
  intro a ha ℓ h1 deep inv span_le u v hu hv du dv w hw
  have mem (g : G) (hg : g ∈ D h) : τ g ∈ (D h).map τ := ⟨g,hg,rfl⟩
  have hm := (D h).mul_mem ((D h).mul_mem ((D h).mul_mem hu hv) ((D h).inv_mem hu)) ((D h).inv_mem hv)
  refine (hc H h hh).2 a ha (fun g => ℓ (τ g)) (fun g hg => deep _ (mem g hg))
    (fun g hg => inv _ (mem g hg)) span_le u v hu hv du dv ?_ w (fun g hg => (hw g hg).1)
    _ _ rfl rfl ?_
  · obtain ⟨X,hX⟩ := du
    obtain ⟨Y,hY⟩ := dv
    refine comm_depth94 a (by omega) (τ u) (τ v) X Y (ℓ (τ (u*v*u⁻¹*v⁻¹)))
      (by rw [← hX]; exact inv _ (mem u hu)) (by rw [← hY]; exact inv _ (mem v hv))
      (deep _ (mem _ hm)) ?_
    simpa only [map_mul, map_inv] using inv _ (mem _ hm)
  · refine (ordered_depth67 (p : ℤ_[p]) a (D h) (fun g => ℓ (τ g))
      (by rw [map_one, h1]) ?_ w hw).2
    intro x hx y hy dx dy
    have completeMatrix : CompleteSpace (Matrix (Fin d) (Fin d) ℚ_[p]) :=
      FiniteDimensional.completeSpace ℚ_[p] _
    simpa only [map_mul] using @pair_error69 p d ‹Fact p.Prime›
      (Matrix (Fin d) (Fin d) ℚ_[p]) inferInstance inferInstance completeMatrix
      (qpMatrix66 p d) (qpMatrix66_continuous p d)
      (qpMatrix66_injective p d) ((D h).map τ) ℓ deep inv a (by omega)
      (τ x) (mem x hx) (τ y) (mem y hy) dx dy
end Q473Plus.Lie.Grid.Model
