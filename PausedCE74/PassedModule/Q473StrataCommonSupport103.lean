import Q473StrataSupportPrincipal
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem commonPrincipalAtSupport103 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    {ι : Type} [Finite ι] (V : ι → Set (PrimeSpectrum (MvPolynomial B K)))
    (op : ∀ j, IsOpen (V j))
    (b : PrimeSpectrum (MvPolynomial B K)) (hb : ∀ j, b ∈ V j)
    (hs : b ∈ (chartFamily E g).base) (p : Good (chartFamily E g)) :
    ∃ η : (chartFamily E g).X, ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g)
        (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (∀ j, (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V j) ∧
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        (Strat22.size (chartFamily (rename Sum.inl s :: E) g)).2 <
        (Strat22.size (chartFamily E g)).2) := by
  obtain ⟨η,s,hs0,hη,hsub,drop⟩ := chartPrincipalDropOfSupport21 E g (⋂ j, V j)
    (isOpen_iInter_of_finite op) b (Set.mem_iInter.mpr hb) hs p
  exact ⟨η,s,hs0,hη,fun j _ hy => Set.mem_iInter.mp (hsub hy) j,drop⟩

theorem commonResidualAtSupport103 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    {ι : Type} [Finite ι] (V : ι → Set (PrimeSpectrum (MvPolynomial B K)))
    (op : ∀ j, IsOpen (V j))
    (b : PrimeSpectrum (MvPolynomial B K)) (hb : ∀ j, b ∈ V j)
    (hs : b ∈ (chartFamily E g).base) (p : Good (chartFamily E g)) :
    ∃ s : MvPolynomial B K,
      (∃ η : (chartFamily E g).X, (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s) ∧
      (∀ y : (chartFamily E g).X, (∃ j, (chartFamily E g).π y ∉ V j) →
        (chartFamily E g).π y ∉ PrimeSpectrum.basicOpen s) ∧
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        (Strat22.size (chartFamily (rename Sum.inl s :: E) g)).2 <
        (Strat22.size (chartFamily E g)).2) := by
  obtain ⟨η,s,_,hη,hsub,drop⟩ := commonPrincipalAtSupport103 E g V op b hb hs p
  refine ⟨s,⟨η,hη⟩,?_,drop⟩
  rintro y ⟨j,hj⟩ hy
  exact hj (hsub j hy)
#print axioms commonPrincipalAtSupport103
#print axioms commonResidualAtSupport103
end Q473Plus.Effect.FiniteProof.Strat23Support
