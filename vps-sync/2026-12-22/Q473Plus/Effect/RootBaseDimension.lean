import Mathlib
namespace Q473Plus.Effect.RelativeConstants
open AlgebraicGeometry
variable {R : Type} [CommRing R]

theorem adjoinRoot_dim_le (r : R) (q : Polynomial (Localization.Away r)) (m : q.Monic) :
    ringKrullDim (AdjoinRoot q) ≤ ringKrullDim R := by
  have : Algebra.IsIntegral (Localization.Away r) (AdjoinRoot q) := AdjoinRoot.isIntegral_of_monic m
  calc
    _ ≤ ringKrullDim (Localization.Away r) := by
      apply Order.krullDim_le_of_strictMono
        (PrimeSpectrum.comap (algebraMap (Localization.Away r) (AdjoinRoot q)))
      intro I J h
      exact Ideal.IsIntegral.under_lt_under (I := I.asIdeal) (J := J.asIdeal) h
    _ ≤ ringKrullDim R := by
      apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R (Localization.Away r)))
      exact fun _ _ h => (IsLocalization.primeSpectrumOrderIso (Submonoid.powers r)
        (Localization.Away r)).strictMono h

theorem adjoinRoot_spec_dim_le (r : R) (q : Polynomial (Localization.Away r)) (m : q.Monic) :
    topologicalKrullDim (Spec (CommRingCat.of (AdjoinRoot q))) ≤ ringKrullDim R :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (AdjoinRoot q)).le.trans
    (adjoinRoot_dim_le r q m)

#print axioms adjoinRoot_spec_dim_le
end Q473Plus.Effect.RelativeConstants
