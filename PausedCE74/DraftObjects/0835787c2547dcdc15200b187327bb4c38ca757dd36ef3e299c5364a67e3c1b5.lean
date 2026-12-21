import HilbertOverlap

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry

theorem hilbert_integral_cover_chart473 {X : Scheme.{0}} (U : X.OpenCover.{0})
    (integral : ∀ i, IsIntegral (U.X i)) :
    ∀ x : X, ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V := by
  intro x
  letI := integral (U.idx x)
  refine ⟨Set.range (U.f (U.idx x)), (U.f (U.idx x)).isOpenEmbedding.isOpen_range,
    ?_, U.covers x⟩
  exact isIrreducible_range (U.f (U.idx x)).continuous

#print axioms hilbert_integral_cover_chart473
end Q473Plus.Effect.Payload

