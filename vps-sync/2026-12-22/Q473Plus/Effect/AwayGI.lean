import Mathlib
namespace Q473Plus.Dominance
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S]

theorem fiberGI_of_tensor (a : A)
    (h : ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[A] S)))))
    (p : PrimeSpectrum A) (hp : p ∈ PrimeSpectrum.basicOpen a) :
    GeometricallyIntegral ((Spec.map (CommRingCat.ofHom (algebraMap A S))).fiberToSpecResidueField p) := by
  let e := Spec.fiberToSpecResidueFieldIso A S p
  have sq : IsPullback e.hom.left _ _ e.hom.right :=
    IsPullback.of_horiz_isIso ⟨e.hom.w⟩
  apply MorphismProperty.of_isPullback (P := @GeometricallyIntegral) sq
  apply h p.asIdeal.ResidueField
  rw [ne_eq, ← RingHom.mem_ker, p.asIdeal.ker_algebraMap_residueField]
  exact (PrimeSpectrum.mem_basicOpen a p).mp hp
#print axioms fiberGI_of_tensor

theorem restrictGI_of_tensor (a : A)
    (h : ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[A] S))))) :
    GeometricallyIntegral ((Spec.map (CommRingCat.ofHom (algebraMap A S))) ∣_
      (PrimeSpectrum.basicOpen a : (Spec (CommRingCat.of A)).Opens)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A S))
  let U : (Spec (CommRingCat.of A)).Opens := PrimeSpectrum.basicOpen a
  rw [geometricallyIntegral_iff, geometrically_iff_forall_fiberToSpecResidueField]
  intro y
  apply (geometricallyIntegral_iff _).mp
  exact MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
    (isPullback_fiberToSpecResidueField_of_isPullback (isPullback_morphismRestrict f U).flip y)
    (fiberGI_of_tensor a h (U.ι y) y.property)
#print axioms restrictGI_of_tensor
end Q473Plus.Dominance
