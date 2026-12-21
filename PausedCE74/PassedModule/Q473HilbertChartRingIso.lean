import Q473HilbertAffineRestriction
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory

theorem hilbert_chart_ring_iso473 {X : Scheme.{0}} (U : X.OpenCover.{0})
    (charts : ∀ i, ∃ A R : CommRingCat.{0}, IsDomain R ∧
      Nonempty (U.X i ≅ Spec A) ∧ Nonempty (R ≅ A)) :
    ∀ x : X, ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V := by
  apply hilbert_affine_restriction_chart473 U
  intro i
  obtain ⟨A, R, hR, ⟨chart⟩, ⟨e⟩⟩ := charts i
  refine ⟨R, hR, chart.hom ≫ Spec.map e.hom, ?_⟩
  infer_instance
end Q473Plus.Effect.Payload
