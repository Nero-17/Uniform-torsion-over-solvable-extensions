import Q473Plus.Effect.ImageFraction
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload

theorem smooth_image_ring {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of k)) [Smooth π]
    (U : X.Opens) [Nonempty U] [IsIntegrallyClosed Γ(X,U)]
    (hU : IsAffineOpen U) (h : genericPoint X ∈ U) :
    letI := baseField π
    let A := (imageRing π U).toSubring
    IsFractionRing A X.functionField ∧ IsIntegrallyClosed A ∧ IsNoetherianRing A ∧
      (∀ t : k, algebraMap k X.functionField t ∈ A) ∧
      (∀ a : A, ∃ f : Γ(X,U), X.presheaf.germ U _ h f = (a : X.functionField)) := by
  let _ := baseField π
  let _ := (baseRing π U).toAlgebra
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  refine ⟨image_fraction π U hU, image_normal π U,
    isNoetherianRing_of_ringEquiv _ (imageEquiv π U).toRingEquiv,
    fun t => (imageRing π U).algebraMap_mem t, ?_⟩
  intro a
  exact a.property

end Q473Plus.Effect.Degree
