import InnerPathHitsNative37
import UniformHitNative38
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry CategoryTheory MvPolynomial Strat22 Topology TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K B T : Type} [Field K]

theorem childBase43 (E : List (MvPolynomial (B ⊕ T) K))
    (b g : MvPolynomial (B ⊕ T) K) (s : MvPolynomial B K)
    (y : (chartFamily (b :: E) (rename Sum.inl s * g)).X) :
    (chartFamily (b :: E) (rename Sum.inl s * g)).π y ∈ PrimeSpectrum.basicOpen s := by
  obtain ⟨j,_,sq,avoid⟩ := chartInnerAvoid72 E b (rename Sum.inl s) g
  rw [← sq, Scheme.Hom.comp_apply]
  let x : PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) := j y
  have miss : Ideal.Quotient.mk (chartIdeal E g)
      (rename some (rename Sum.inl s)) ∉ x.asIdeal := (avoid y).2
  rw [MvPolynomial.rename_rename] at miss
  exact miss

#print axioms childBase43
end Q473Plus.Effect.FiniteProof.Strat23Support
