import Q473StrataCoordinateLowerNative40
import Q473StrataCoordinateUpperNative42
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem coordinatePrimeBoundNative42 {K σ ι : Type*} [Field K] [Fintype σ]
    (m : ι → σ →₀ ℕ) (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (sub : initialSpanNative38 K m ≤ P) :
    ringKrullDim (MvPolynomial σ K ⧸ P) ≤
      ⨆ S : {T : Finset σ // ∀ i, ¬ (m i).support ⊆ T}, ringKrullDim (MvPolynomial ↥S.val K) := by
  obtain ⟨S,avoid,_,le⟩ := coordinateUpperNative42 m P sub
  exact le.trans (le_iSup (fun T : {T : Finset σ // ∀ i, ¬ (m i).support ⊆ T} =>
    ringKrullDim (MvPolynomial ↥T.val K)) ⟨S,avoid⟩)

#print axioms coordinatePrimeBoundNative42
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
