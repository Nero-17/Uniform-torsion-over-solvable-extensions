import Q473Plus.Effect.ImageAtlas
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) [Nonempty V]

theorem image_fraction (hv : IsAffineOpen V) :
    letI := baseField π
    IsFractionRing (imageRing π V) X.functionField := by
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen X V hv
  apply IsFractionRing.of_ringEquiv_left (imageEquiv π V).symm.toRingEquiv
  intro a
  exact (congrArg (fun z : imageRing π V => (z : X.functionField))
    ((imageEquiv π V).apply_symm_apply a)).symm

theorem image_normal [IsIntegrallyClosed Γ(X,V)] :
    IsIntegrallyClosed (imageRing π V) := by
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  exact IsIntegrallyClosed.of_equiv (imageEquiv π V).toRingEquiv
end
end Q473Plus.Effect.Payload
