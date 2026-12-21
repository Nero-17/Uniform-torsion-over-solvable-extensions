import Q473StrataCommonGeneric
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem commonPrincipalDenseNative {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    {ι : Type} [Finite ι] (V : ι → Set (PrimeSpectrum (MvPolynomial B K)))
    (op : ∀ j, IsOpen (V j))
    (dense : Dense (chartFamily E g).base) (hne : ∀ j, (V j).Nonempty)
    (p : Good (chartFamily E g)) :
    ∃ η : (chartFamily E g).X, ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g)
        (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (∀ j, (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V j) ∧
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        (Strat22.size (chartFamily (rename Sum.inl s :: E) g)).2 <
        (Strat22.size (chartFamily E g)).2) := by
  apply commonPrincipalGeneric103 E g V op _ p
  intro j
  obtain ⟨b, hb⟩ := hne j
  obtain ⟨y, hy, hs⟩ := mem_closure_iff.mp (dense b) (V j) (op j) hb
  exact ⟨y, hs, hy⟩
end Q473Plus.Effect.FiniteProof.Strat23Support
