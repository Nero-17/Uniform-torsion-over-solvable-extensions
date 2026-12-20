import LogsSurj
import Q473Plus.Lie.PowerSplit

namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace Q473Plus.Exact

set_option maxHeartbeats 1000000 in
theorem actualLogLattice_bracket {p d : ℕ} [Fact p.Prime] {T : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T] [Algebra ℚ T]
    (ι : Mat d p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat d p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
      (expSeries ℚ_[p] T).radius)
    (U : Subgroup (Mat d p)ˣ)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a) :
    ∀ x ∈ actualLogLattice ι U, ∀ y ∈ actualLogLattice ι U,
      x*y-y*x ∈ scaled (p : ℤ_[p]) 12 (actualLogLattice ι U) := by
  obtain ⟨X, _, deep, ex⟩ := grid_log_exists ι cont inj small U level
  have eq : actualLogLattice ι U = logGrid U X := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨g,hg,a,rfl,ha⟩
      let u : U := ⟨g,hg⟩
      have sm : ι (X u) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
        obtain ⟨b,hb⟩ := deep u
        rw [hb]
        exact small b
      have he : exp (ι (X u)) = exp (ι ((p : ℤ_[p])^2 • a)) :=
        (ex u).trans ha.symm
      have hx : X u = (p : ℤ_[p])^2 • a := by
        apply inj
        simpa using log_intertwine sm (small a) (a := 1) (by simp [he])
      exact ⟨X u, Submodule.subset_span ⟨u,rfl⟩, by
        change (p : ℤ_[p])^(2*d^2+12) • X u = _
        rw [hx]⟩
    · rintro _ ⟨z,hz,rfl⟩
      change (p : ℤ_[p])^(2*d^2+12) • z ∈ actualLogLattice ι U
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨g,rfl⟩ := hz
        obtain ⟨a,ha⟩ := deep g
        apply Submodule.subset_span
        exact ⟨g.val,g.property,a,by rw [ha],by rw [← ha]; exact ex g⟩
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx
  rw [eq]
  exact matrix_log_lattice_power ι cont inj small U X level deep ex

end Q473Plus.Lie.Grid.Model
