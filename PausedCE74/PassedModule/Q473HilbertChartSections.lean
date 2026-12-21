import Q473HilbertChartRingIso

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory

theorem hilbert_chart_sections473 {X : Scheme.{0}} (U : X.OpenCover.{0})
    (affine : ∀ i, IsAffine (U.X i))
    (domains : ∀ i, IsDomain Γ(U.X i, ⊤)) :
    ∀ x : X, ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V := by
  apply hilbert_chart_ring_iso473 U
  intro i
  letI : IsAffine (U.X i) := affine i
  exact ⟨Γ(U.X i, ⊤), Γ(U.X i, ⊤), domains i, ⟨(U.X i).isoSpec⟩, ⟨Iso.refl _⟩⟩

#print axioms hilbert_chart_sections473
end Q473Plus.Effect.Payload
