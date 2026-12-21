import ExactJoinLie19NoLineDetect

namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace

variable {p d : ℕ} [Fact p.Prime] {T : Type}
  [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T] [Algebra ℚ T]
  (ι : Mat d p →+* T) (U : Subgroup (Mat d p)ˣ)

/-- Integral exponential preimages at depth two, scaled before taking the span. -/
noncomputable def actualLogLattice : Submodule ℤ_[p] (Mat d p) :=
  Submodule.span ℤ_[p] {Y | ∃ g ∈ U, ∃ a : Mat d p,
    Y = (p : ℤ_[p])^(2*d^2+12) • ((p : ℤ_[p])^2 • a) ∧
    exp (ι ((p : ℤ_[p])^2 • a)) = ι (g : Mat d p)}

theorem actualLogLattice_logs
    (hexp : ∀ g ∈ U, ∃ a : Mat d p,
      exp (ι ((p : ℤ_[p])^2 • a)) = ι (g : Mat d p)) :
    ∀ g ∈ U, ∃ x : actualLogLattice ι U, ∃ X : Mat d p,
      (actualLogLattice ι U).subtype x = (p : ℤ_[p])^(2*d^2+12) • X ∧
      (∃ a : Mat d p, X = (p : ℤ_[p])^2 • a) ∧
      exp (ι X) = ι (g : Mat d p) := by
  intro g hg
  obtain ⟨a, ha⟩ := hexp g hg
  have hm : (p : ℤ_[p])^(2*d^2+12) • ((p : ℤ_[p])^2 • a) ∈
      actualLogLattice ι U := by
    apply Submodule.subset_span
    exact ⟨g, hg, a, rfl, ha⟩
  exact ⟨⟨_, hm⟩, (p : ℤ_[p])^2 • a, rfl, ⟨a, rfl⟩, ha⟩

theorem actualLogLattice_deep (x : actualLogLattice ι U) :
    ∃ a : Mat d p, (x : Mat d p) = (p : ℤ_[p])^(2*d^2+14) • a := by
  have h := x.property
  unfold actualLogLattice at h
  change ∃ a : Mat d p, x.val = (p : ℤ_[p])^(2*d^2+14) • a
  generalize x.val = y at h ⊢
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g, hg, a, rfl, ha⟩ := hz
    exact ⟨a, by rw [smul_smul, ← pow_add]⟩
  | zero => exact ⟨0, by rw [smul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a+b, (smul_add _ _ _).symm⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, smul_comm _ _ _⟩

end Q473Plus.Lie.Grid.Model

