import LogsActual
import Q473Plus.Lie.GridFromLevel

namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace

theorem actualLogLattice_from_level {p d : ℕ} [Fact p.Prime] {T : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T] [Algebra ℚ T]
    (ι : Mat d p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat d p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
      (expSeries ℚ_[p] T).radius)
    (U : Subgroup (Mat d p)ˣ)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a) :
    ∀ g ∈ U, ∃ x : actualLogLattice ι U, ∃ X : Mat d p,
      (actualLogLattice ι U).subtype x = (p : ℤ_[p])^(2*d^2+12) • X ∧
      (∃ a : Mat d p, X = (p : ℤ_[p])^2 • a) ∧
      exp (ι X) = ι (g : Mat d p) := by
  obtain ⟨X, _, deep, expX⟩ := grid_log_exists ι cont inj small U level
  apply actualLogLattice_logs ι U
  intro g hg
  obtain ⟨a, ha⟩ := deep ⟨g, hg⟩
  exact ⟨a, by rw [← ha]; exact expX ⟨g, hg⟩⟩

end Q473Plus.Lie.Grid.Model
