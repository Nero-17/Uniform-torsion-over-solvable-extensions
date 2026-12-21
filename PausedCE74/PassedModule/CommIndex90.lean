import IndexReturn68
import CommLog73
import ExpLift73
import LogsActual
namespace Q473Plus.Lie.Grid.Model
open Matrix NormedSpace Q473Plus.Lie.Nearby
open scoped commutatorElement Matrix.Norms.Operator
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem comm_index90 {G : Type*} [Group G] {ι : Type} [Fintype ι]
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

      ∀ ℓ : G → M,
      (∀ g ∈ D h, ∃ b : M, ℓ g = (p : ℤ_[p])^2 • b) →
      (∀ g ∈ D h, exp (qpMatrix66 p d (ℓ g)) = qpMatrix66 p d (τ g).val) →
      Submodule.span ℚ_[p] (j '' (actualLogLattice (qpMatrix66 p d) ((D h).map τ) : Set M)) ≤ T →
      ∀ u v : G, u ∈ D h → v ∈ D h →
      (∃ X, ℓ u = (p : ℤ_[p])^a • X) →
      (∃ Y, ℓ v = (p : ℤ_[p])^a • Y) →
      (∃ Z, ℓ (u*v*u⁻¹*v⁻¹) = (p : ℤ_[p])^(2*a) • Z) →
      ∀ w : List G, (∀ g ∈ w, g ∈ D h) →
      ∀ U V : M, U = ℓ (u*v*u⁻¹*v⁻¹) - (ℓ u * ℓ v - ℓ v * ℓ u) →
      V = ℓ w.prod - (w.map ℓ).sum →
      (∃ Y, V = (p : ℤ_[p])^(4*a-1) • Y) →
      ∃ z ∈ matrixBracketSpan52 ((fun x : M => (p : ℤ_[p])^a • x) '' bracketWords24 L h),
        U + V = (p : ℤ_[p]) • z := by

  obtain ⟨c,hc⟩ := index_return68 τ D step r L gen clear base none j T closed s index
  refine ⟨c, ?_⟩
  intro H h hh
  refine ⟨(hc H h hh).1, ?_⟩
  intro a ha ℓ deep inv span_le u v hu hv du dv dc w hw U V eU eV dV
  have logs : ∀ g ∈ D h, j (ℓ g) ∈ T := by
    intro g hg
    obtain ⟨b,hb⟩ := deep g hg
    have hm : (p : ℤ_[p])^(2*d^2+12) • ℓ g ∈ actualLogLattice (qpMatrix66 p d) ((D h).map τ) := by
      unfold actualLogLattice
      apply Submodule.subset_span
      refine ⟨τ g, ⟨g,hg,rfl⟩, b, by rw [hb], ?_⟩
      rw [← hb]
      exact inv g hg
    apply integral_saturated50 j.toLinearMap T (ℓ g) (2*d^2+12)
    exact span_le (Submodule.subset_span ⟨_,hm,rfl⟩)
  refine (hc H h hh).2 a ha ℓ logs u v hu hv w hw U V eU eV ?_ dV
  obtain ⟨X,hX⟩ := du
  obtain ⟨Y,hY⟩ := dv
  obtain ⟨Z,hZ⟩ := dc
  have hm := (D h).mul_mem ((D h).mul_mem ((D h).mul_mem hu hv) ((D h).inv_mem hu)) ((D h).inv_mem hv)
  have hz := exp_lift73 (2*a) (by omega) Z (τ (u*v*u⁻¹*v⁻¹)).val (by rw [← hZ]; exact inv _ hm)
  rw [show 2*(2*a)-1 = 4*a-1 by omega, map_mul, map_mul, map_mul, map_inv, map_inv] at hz
  rw [eU, hX, hY, hZ]
  exact comm_log73 (p : ℤ_[p]) a (by omega) (τ u) (τ v) X Y _ 
    (exp_lift73 a (by omega) X _ (by rw [← hX]; exact inv _ hu))
    (exp_lift73 a (by omega) Y _ (by rw [← hY]; exact inv _ hv)) hz
end Q473Plus.Lie.Grid.Model
