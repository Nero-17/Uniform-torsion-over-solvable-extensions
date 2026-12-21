import Q473StrataChevalleyN
import Q473StrataOpenN
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory

theorem largestSmoothBaseOpen21 {X B : Scheme} (f : X ⟶ B)
    [LocallyOfFinitePresentation f]
    (η : B) (generic : ∀ U : Set B, IsOpen U → U.Nonempty → η ∈ U)
    (smoothAbove : ∀ x : X, f x = η → x ∈ f.smoothLocus)
    (pieces : ∃ p : Finset (Set B × Set B),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧
        f '' (f.smoothLocus : Set X)ᶜ = ⋃ i ∈ p, i.1 ∩ i.2) :
    ∃ V : Set B, IsOpen V ∧ η ∈ V ∧ f ⁻¹' V ⊆ f.smoothLocus ∧
      ∀ W : Set B, IsOpen W → f ⁻¹' W ⊆ f.smoothLocus → W ⊆ V := by
  apply Q473.Strata.avoidBadClosure f f.smoothLocus η
  refine avoidFiniteLocallyClosed η generic _ ?_ pieces
  rintro ⟨x, hx, h⟩
  exact hx (smoothAbove x h)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked

