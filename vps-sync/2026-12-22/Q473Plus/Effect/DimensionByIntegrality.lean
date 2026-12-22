import Mathlib

namespace Q473Plus.Effect

theorem ringKrullDim_le_of_integral_adjoin {k S : Type*} [Field k] [CommRing S]
    [Algebra k S] {d : ℕ} (x : Fin d → S)
    (integral : Algebra.IsIntegral (Algebra.adjoin k (Set.range x)) S) :
    ringKrullDim S ≤ d := by
  calc
    ringKrullDim S ≤ ringKrullDim (Algebra.adjoin k (Set.range x)) := by
      apply Order.krullDim_le_of_strictMono
        (PrimeSpectrum.comap (algebraMap (Algebra.adjoin k (Set.range x)) S))
      intro I J h
      exact Ideal.IsIntegral.under_lt_under (I := I.asIdeal) (J := J.asIdeal) h
    _ ≤ ringKrullDim (MvPolynomial (Fin d) k) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ringKrullDim_le_of_surjective (MvPolynomial.aeval (R := k) x).rangeRestrict.toRingHom
        (MvPolynomial.aeval (R := k) x).rangeRestrict_surjective
    _ = d := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
#print axioms ringKrullDim_le_of_integral_adjoin
end Q473Plus.Effect
