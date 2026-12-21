import Q473StrataOpenK
import Q473StrataProjectionDrop

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem chartLivePrefixDrop21 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (p : Good (chartFamily E g))
    (U : Set (PrimeSpectrum (MvPolynomial B K))) (D : Set (chartFamily E g).X)
    (hU : IsOpen U) (hD : IsOpen D)
    (hop : IsOpenMap (fun x : ↥((chartFamily E g).π ⁻¹' U) =>
      (⟨(chartFamily E g).π x.val, x.property⟩ : U)))
    (η : (chartFamily E g).X) (hd : η ∈ D) (hu : (chartFamily E g).π η ∈ U)
    (r : ℕ) (dim : ∀ b ∈ U, topologicalKrullDim ↥((chartFamily E g).π ⁻¹' {b}) ≤ r) :
    ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g) (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (∀ b ∈ (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))),
        b ∈ U ∧ (∃ x ∈ D, (chartFamily E g).π x = b) ∧
        topologicalKrullDim ↥((chartFamily E g).π ⁻¹' {b}) ≤ r) ∧
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        (Strat22.size (chartFamily (rename Sum.inl s :: E) g)).2 <
          (Strat22.size (chartFamily E g)).2) := by
  obtain ⟨op, _, live, _⟩ := Q473.Strata.shrinkOverOpenLive
    (chartFamily E g).π hU hD hop ⟨η, hd, hu⟩ r dim
  obtain ⟨s, nz, mem, sub, drop⟩ := chartProjectionPrincipalDrop21 E g
    (U ∩ (chartFamily E g).π '' D) op η ⟨hu, η, hd, rfl⟩ p
  exact ⟨s, nz, mem, fun b hb => ⟨(sub hb).1, live b (sub hb)⟩, drop⟩

#print axioms chartLivePrefixDrop21
end Q473Plus.Effect.FiniteProof.Strat23Support
