import Q473StrataCoordinateQuotientNative38
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem coordinateLowerNative40 {σ ι : Type*} (K : Type*) [Field K]
    (m : ι → σ →₀ ℕ) (S : Finset σ) (avoid : ∀ i, ¬ (m i).support ⊆ S) :
    ringKrullDim (MvPolynomial ↥S K) ≤ ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) := by
  obtain ⟨f,surj,_⟩ := coordinateQuotientNative38 K m S avoid
  exact ringKrullDim_le_of_surjective f surj

theorem coordinateLowerAllNative40 {σ ι : Type*} (K : Type*) [Field K]
    (m : ι → σ →₀ ℕ) :
    (⨆ S : {T : Finset σ // ∀ i, ¬ (m i).support ⊆ T}, ringKrullDim (MvPolynomial ↥S.val K)) ≤
      ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) := by
  exact iSup_le fun S => coordinateLowerNative40 K m S.val S.property

#print axioms coordinateLowerAllNative40
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
