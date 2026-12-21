import Q473HilbertIntegralCover

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory

theorem hilbert_affine_restriction_chart473 {X : Scheme.{0}} (U : X.OpenCover.{0})
    (charts : ∀ i, ∃ R : CommRingCat.{0}, IsDomain R ∧
      ∃ f : U.X i ⟶ Spec R, IsOpenImmersion f) :
    ∀ x : X, ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V := by
  intro x
  obtain ⟨y, hy⟩ := U.covers x
  obtain ⟨R, hR, f, hf⟩ := charts (U.idx x)
  letI : Nonempty (U.X (U.idx x)) := ⟨y⟩
  letI : IsIntegral (Spec R) := (affine_isIntegral_iff R).mpr hR
  letI : IsOpenImmersion f := hf
  letI : IsIntegral (U.X (U.idx x)) := isIntegral_of_isOpenImmersion f
  exact ⟨Set.range (U.f (U.idx x)), (U.f (U.idx x)).isOpenEmbedding.isOpen_range,
    isIrreducible_range (U.f (U.idx x)).continuous, y, hy⟩

#print axioms hilbert_affine_restriction_chart473
end Q473Plus.Effect.Payload
