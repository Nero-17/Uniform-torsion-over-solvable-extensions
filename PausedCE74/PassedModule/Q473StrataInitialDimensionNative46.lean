import Q473StrataPrimeIntervalNative46
import Q473StrataUpperChainDimNative46
import Q473StrataCoordinatePrimeBoundNative42
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
open scoped ENat

theorem primeSupNative46 {R : Type*} [CommRing R] (I : Ideal R) (D : WithBot ℕ∞)
    (bound : ∀ P : Ideal R, P.IsPrime → I ≤ P → ringKrullDim (R ⧸ P) ≤ D) :
    ringKrullDim (R ⧸ I) ≤ D := by
  apply upperChainDimNative46 (α := PrimeSpectrum (R ⧸ I))
  intro x
  rw [← Order.krullDim_eq_of_orderIso (primeIntervalNative46 x)]
  refine (pointDimNative46 I x).trans (bound _ (inferInstance) ?_)
  intro r hr
  change Ideal.Quotient.mk I r ∈ x.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  exact x.asIdeal.zero_mem

theorem initialDimensionNative46 {σ ι : Type*} [Fintype σ] (K : Type*) [Field K]
    (m : ι → σ →₀ ℕ) :
    ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) =
      ⨆ S : {T : Finset σ // ∀ i, ¬ (m i).support ⊆ T}, ringKrullDim (MvPolynomial ↥S.val K) := by
  refine le_antisymm (primeSupNative46 _ _ ?_) (coordinateLowerAllNative40 K m)
  intro P h sub
  letI := h
  exact coordinatePrimeBoundNative42 m P sub

#print axioms initialDimensionNative46
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
