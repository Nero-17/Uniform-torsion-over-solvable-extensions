import Q473HilbertChartSections

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory

theorem hilbert_source_sections473 {X : Scheme.{0}} (U : X.OpenCover.{0})
    (affine : ∀ i, IsAffine (U.X i))
    (integral : ∀ i, IsIntegral (U.X i)) :
    ∀ i, IsDomain Γ(U.X i, ⊤) := by
  intro i
  letI := affine i
  letI := integral i
  letI : Nonempty (Spec Γ(U.X i, ⊤)) :=
    Nonempty.map (U.X i).isoSpec.hom inferInstance
  exact (affine_isIntegral_iff Γ(U.X i, ⊤)).mp
    (isIntegral_of_isOpenImmersion (U.X i).isoSpec.inv)

theorem hilbert_source_chart473 {X : Scheme.{0}} (U : X.OpenCover.{0})
    (affine : ∀ i, IsAffine (U.X i))
    (integral : ∀ i, IsIntegral (U.X i)) :
    ∀ x : X, ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V :=
  hilbert_chart_sections473 U affine (hilbert_source_sections473 U affine integral)

#print axioms hilbert_source_chart473
end Q473Plus.Effect.Payload
