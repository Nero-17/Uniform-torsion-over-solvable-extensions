import Q473VolumePowerFinite
namespace Q473Plus.Cad
open Module

theorem volume_length_from_fibre_quotient (K : Type*) [Field K]
    {R B : Type*} [CommRing R] [IsDomain R] [Algebra K R]
    [CommRing B] [Algebra K B] [Module.Finite K B]
    (t : R) (ht : t ≠ 0) (m : Ideal B)
    (identify : (B ⧸ m) ≃ₐ[K] (R ⧸ (Ideal.span {t} : Ideal R))) (n : ℕ) :
    finrank K (R ⧸ (Ideal.span {t} : Ideal R) ^ n) =
      n * finrank K (B ⧸ m) := by
  let f := identify.toLinearEquiv.toLinearMap.comp (m.mkQ.restrictScalars K)
  have onto : Function.Surjective f := identify.surjective.comp m.mkQ_surjective
  rw [volume_power_length_from_finite_fibre K t ht f onto n,
    identify.toLinearEquiv.finrank_eq]

#print axioms volume_length_from_fibre_quotient
end Q473Plus.Cad
