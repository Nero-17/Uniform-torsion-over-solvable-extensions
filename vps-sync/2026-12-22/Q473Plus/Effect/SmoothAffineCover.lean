import Q473Plus.Effect.ImageRing
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} {K I : Type} [Field K]
    (π : X ⟶ Spec (CommRingCat.of K)) (U : I → X.Opens)
theorem smooth_of_affine_cover (aff : ∀ i, IsAffineOpen (U i)) (cov : iSup U = ⊤)
    (sm : ∀ i, letI := (baseRing π (U i)).toAlgebra
               Algebra.Smooth K Γ(X,U i)) : Smooth π := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth)
    (fun i => ⟨U i,aff i⟩) cov fun i => ?_
  have H := RingHom.Smooth.propertyIsLocal.respectsIso
  rw [← H.cancel_left_isIso (Scheme.ΓSpecIso (.of K)).inv]
  exact sm i
end Q473Plus.Effect.Payload
