import Q473StrataLiftP
import AtlasStrat23SupportDrop
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22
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
  obtain ⟨s, hs, sub⟩ := principalInsideImage21 id (by exact ⟨TopologicalSpace.induced_id.symm⟩) V op
    ((chartFamily E g).π η) hb
  refine ⟨s, ?_, hs, sub⟩
  intro hz
  apply hs
  let x : PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) := η
  change Ideal.Quotient.mk (chartIdeal E g)
    (rename (fun i : B => some (Sum.inl i)) s) ∈ x.asIdeal
  rw [hz]
  exact Ideal.zero_mem _
#print axioms chartProjectionPrincipal21
end Q473Plus.Effect.FiniteProof.Strat23Support
