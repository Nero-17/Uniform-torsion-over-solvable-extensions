import Q473Plus.Effect.RefinedDifferentials
import Q473Plus.Effect.ImageFraction
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {K J : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (aff : ∀ i, IsAffineOpen (U i))

include aff in
theorem image_refinement :
    letI := baseField π
    ∃ t : ∀ i, Finset (imageRing π (U i)), ∀ i,
      Ideal.span (t i : Set (imageRing π (U i))) = ⊤ ∧
      ∀ r ∈ t i, r ≠ 0 ∧ refinedDifferentials K (imageRing π (U i)) X.functionField r := by
  let _ := baseField π
  refine Classical.axiomOfChoice (r := fun i (t : Finset (imageRing π (U i))) =>
    Ideal.span (t : Set (imageRing π (U i))) = ⊤ ∧
    ∀ r ∈ t, r ≠ 0 ∧ refinedDifferentials K (imageRing π (U i)) X.functionField r) ?_
  intro i
  have : IsFractionRing (imageRing π (U i)) X.functionField := image_fraction π _ (aff i)
  exact smooth_generic_refinement X.functionField π (atlasMap π U aff i) (atlas_base π U aff i)
end
end Q473Plus.Effect.Payload
