import Q473StrataCommonSupport103
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem commonPrincipalGeneric103 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    {ι : Type} [Finite ι] (V : ι → Set (PrimeSpectrum (MvPolynomial B K)))
    (op : ∀ j, IsOpen (V j))
    (hit : ∀ j, ∃ b ∈ (chartFamily E g).base, b ∈ V j)
    (p : Good (chartFamily E g)) :
    ∃ η : (chartFamily E g).X, ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g)
        (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (∀ j, (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V j) ∧
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        (Strat22.size (chartFamily (rename Sum.inl s :: E) g)).2 <
        (Strat22.size (chartFamily E g)).2) := by
  letI : IsIntegral (chartFamily E g).X := by
    change IsIntegral (Spec (CommRingCat.of (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)))
    exact (affine_isIntegral_iff _).mpr (by infer_instance)
  let η := genericPoint (chartFamily E g).X
  apply commonPrincipalAtSupport103 E g V op ((chartFamily E g).π η) _ _ p
  · intro j
    obtain ⟨b,hs,hb⟩ := hit j
    change b ∈ closure (Set.range (chartFamily E g).π) at hs
    obtain ⟨_,hy,y,rfl⟩ := mem_closure_iff.mp hs (V j) (op j) hb
    exact ((genericPoint_specializes y).map (chartFamily E g).π.continuous).mem_open (op j) hy
  · exact subset_closure (Set.mem_range_self η)
#print axioms commonPrincipalGeneric103
end Q473Plus.Effect.FiniteProof.Strat23Support
