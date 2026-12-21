import Q473StrataStandardRepresentativesNative38
import Q473StrataFilteredRankNative46
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem quotientFilterNative50 {σ ι K : Type*} [Field K]
    (m : ι → σ →₀ ℕ) (I : Ideal (MvPolynomial σ K))
    (ctrl : ∀ p ∈ I, p ≠ 0 → ∃ n, p.coeff n ≠ 0 ∧ ∃ i, m i ≤ n)
    (P S : Submodule K (MvPolynomial σ K)) (hle : S ≤ P)
    (std : ∀ p ∈ S, ∀ n, p.coeff n ≠ 0 → ∀ i, ¬ m i ≤ n)
    (rep : ∀ p ∈ P, ∃ s ∈ S, Ideal.Quotient.mk I s = Ideal.Quotient.mk I p) :
    Module.finrank K ↥(P.map (Ideal.Quotient.mkₐ K I).toLinearMap) =
      Module.finrank K ↥S := by
  refine filteredRankNative46 (Ideal.Quotient.mkₐ K I).toLinearMap P S hle rep ?_
  intro p hp q hq eq
  exact standardRepresentativesNative38 m I ctrl p q (std p hp) (std q hq) eq

#print axioms quotientFilterNative50
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
