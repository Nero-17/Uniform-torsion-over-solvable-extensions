import LogErrors66
import LogsActual
namespace Q473Plus.Lie.Grid.Model
open Greenberg NormedSpace
variable {p d : ℕ} [Fact p.Prime] {T : Type}
  [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T] [Algebra ℚ T]

theorem actual_log_errors67
    (ι : Mat d p →ₐ[ℤ_[p]] Matrix (Fin d) (Fin d) ℚ_[p])
    (f : Mat d p →+* T) (H : Subgroup (Mat d p)ˣ)
    (ℓ : (Mat d p)ˣ → Mat d p)
    (deep : ∀ g ∈ H, ∃ a : Mat d p, ℓ g = (p : ℤ_[p])^2 • a)
    (inv : ∀ g ∈ H, exp (f (ℓ g)) = f (g : Mat d p))
    (L : Submodule ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]))
    (span_le : Submodule.span ℚ_[p] (ι '' (actualLogLattice f H : Set (Mat d p))) ≤ L)
    (closed : ∀ x ∈ L, ∀ y ∈ L, x*y-y*x ∈ L)
    (u v : (Mat d p)ˣ) (hu : u ∈ H) (hv : v ∈ H)
    (w : List (Mat d p)ˣ) (hw : ∀ g ∈ w, g ∈ H) :
    ι (ℓ (u*v*u⁻¹*v⁻¹) - (ℓ u * ℓ v - ℓ v * ℓ u)) ∈ L ∧
    ι (ℓ w.prod - (w.map ℓ).sum) ∈ L := by
  have logs : ∀ g ∈ H, ι (ℓ g) ∈ L := by
    intro g hg
    obtain ⟨a, ha⟩ := deep g hg
    have hm : (p : ℤ_[p])^(2*d^2+12) • ℓ g ∈ actualLogLattice f H := by
      unfold actualLogLattice
      apply Submodule.subset_span
      refine ⟨g, hg, a, by rw [ha], ?_⟩
      rw [← ha]
      exact inv g hg
    apply integral_saturated50 ι.toLinearMap L (ℓ g) (2*d^2+12)
    exact span_le (Submodule.subset_span ⟨_, hm, rfl⟩)
  exact ⟨(log_errors66 ι L closed H ℓ logs u v hu hv w hw _ (Or.inl rfl)).1,
    (log_errors66 ι L closed H ℓ logs u v hu hv w hw _ (Or.inr rfl)).1⟩
end Q473Plus.Lie.Grid.Model
