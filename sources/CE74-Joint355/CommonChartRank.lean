import AtlasStrat23Support
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked Strat22 MvPolynomial
variable {K B T : Type} [Field K] [Finite B] [Finite T]
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
theorem polynomialBound (K I : Type) [Field K] [Finite I] :
    topologicalKrullDim (Spec (CommRingCat.of (MvPolynomial I K))) < ↑(Nat.card I + 1) := by
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial I K)) < _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.cast_lt]
  exact Nat.lt_succ_self _

theorem chartRank (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (promise : (chartFamily E g).FibreAt ℂ)
    (t : LocallyOfFiniteType (chartFamily E g).t)
    (p : LocallyOfFiniteType (chartFamily E g).π) :
    Good (chartFamily E g) := by
  let G := chartFamily E g
  have bx : topologicalKrullDim G.X < ↑(Nat.card (Option (B ⊕ T)) + 1) := by
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)) < _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    refine lt_of_le_of_lt (ringKrullDim_le_of_surjective (Ideal.Quotient.mk (chartIdeal E g))
      Ideal.Quotient.mk_surjective) ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.cast_lt]
    exact Nat.lt_succ_self _
  have bb : topologicalKrullDim G.B < ↑(Nat.card B + 1) := polynomialBound K B
  let a : Ranked K := ⟨G,Nat.card (Option (B ⊕ T)) + 1,Nat.card B + 1,
    lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) bb,
    fun _ _ => lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _)
      (lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) bx)⟩
  refine ⟨a,rfl,promise,t,p,?_,?_,chart_base E g,?_,lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) bb⟩
  · change CompactSpace (PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g))
    infer_instance
  · change CompactSpace (PrimeSpectrum (MvPolynomial B K))
    infer_instance
  · refine ⟨Unit,inferInstance,fun _ => ⊤,fun _ => ⊤,?_⟩
    intro x
    exact ⟨fun _ => ⟨(),trivial,trivial⟩,fun _ => trivial⟩
#print axioms chartRank
end Q473Plus.Effect.FiniteProof.Strat23Support
