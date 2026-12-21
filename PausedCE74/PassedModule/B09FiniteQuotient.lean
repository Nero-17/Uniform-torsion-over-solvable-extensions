import Q473VolumePowerFinite
namespace Q473Plus.Cad
open Module

theorem b09_length_from_finite_quotient (K : Type*) [Field K]
    {R B : Type*} [CommRing R] [IsDomain R] [Algebra K R]
    [CommRing B] [Algebra K B]
    (t : R) (ht : t ≠ 0) (m : Ideal B) [Module.Finite K (B ⧸ m)]
    (identify : (B ⧸ m) ≃ₐ[K] (R ⧸ (Ideal.span {t} : Ideal R))) (n : ℕ) :
    finrank K (R ⧸ (Ideal.span {t} : Ideal R) ^ n) =
      n * finrank K (B ⧸ m) := by
  rw [volume_power_length_from_finite_fibre K t ht
    identify.toLinearEquiv.toLinearMap identify.surjective n,
    identify.toLinearEquiv.finrank_eq]

#print axioms b09_length_from_finite_quotient
end Q473Plus.Cad
