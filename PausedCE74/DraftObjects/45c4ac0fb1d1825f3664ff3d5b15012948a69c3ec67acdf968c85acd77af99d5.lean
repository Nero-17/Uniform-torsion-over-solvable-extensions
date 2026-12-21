import AtlasStrat23Support
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem chartProjectionPrincipal21 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (V : Set (PrimeSpectrum (MvPolynomial B K))) (op : IsOpen V)
    (η : (chartFamily E g).X) (hb : (chartFamily E g).π η ∈ V) :
    ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g)
        (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V := by
  obtain ⟨Z, eq⟩ := PrimeSpectrum.isClosed_iff_zeroLocus.mp op.isClosed_compl
  have avoid : ¬ Z ⊆ (((chartFamily E g).π η).asIdeal : Set (MvPolynomial B K)) := by
    intro h
    have bad : (chartFamily E g).π η ∈ Vᶜ := by
      rw [eq]
      exact h
    exact bad hb
  obtain ⟨s, hs, miss⟩ := Set.not_subset.mp avoid
  refine ⟨s, ?_, miss, ?_⟩
  · intro zero
    apply miss
    change Ideal.Quotient.mk (chartIdeal E g) (rename (fun i : B => some (Sum.inl i)) s) ∈ η.asIdeal
    rw [zero]
    exact η.asIdeal.zero_mem
  · intro y hy
    by_contra out
    have bad : y ∈ Vᶜ := out
    rw [eq] at bad
    exact hy (bad hs)
#print axioms chartProjectionPrincipal21
end Q473Plus.Effect.FiniteProof.Strat23Support
