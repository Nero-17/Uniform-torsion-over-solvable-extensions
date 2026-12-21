import Q473StrataProjectionDrop
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem chartPrincipalDropOfSupport21 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (V : Set (PrimeSpectrum (MvPolynomial B K))) (op : IsOpen V)
    (b : PrimeSpectrum (MvPolynomial B K)) (hb : b ∈ V) (hs : b ∈ (chartFamily E g).base) (p : Good (chartFamily E g)) :
    ∃ η : (chartFamily E g).X, ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g)
        (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V ∧
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        (Strat22.size (chartFamily (rename Sum.inl s :: E) g)).2 <
        (Strat22.size (chartFamily E g)).2) := by
  change b ∈ closure (Set.range (chartFamily E g).π) at hs
  obtain ⟨y, hy, η, rfl⟩ := mem_closure_iff.mp hs V op hb
  exact ⟨η, chartProjectionPrincipalDrop21 E g V op η hy p⟩

#print axioms chartPrincipalDropOfSupport21
end Q473Plus.Effect.FiniteProof.Strat23Support
