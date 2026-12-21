import AtlasStrat23Restrict

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open AlgebraicGeometry MvPolynomial CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K B T : Type} [Field K]

theorem chart_occurs (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    {n : ℕ} (hn : 0 < n) :
    (chartFamily E g).occurs n ↔ (Strat22.chartFamily E g).occurs n := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact ⟨b,⟨hb.1,trivial⟩,he⟩
  rintro ⟨b,hb,⟨e⟩⟩
  refine ⟨b,⟨hb.1,?_⟩,⟨e⟩⟩
  let x := e ⟨0,hn⟩
  apply subset_closure
  exact ⟨x.val (IsLocalRing.closedPoint K),
    congrArg (fun f : Spec (CommRingCat.of K) ⟶ (Strat22.chartFamily E g).B =>
      f (IsLocalRing.closedPoint K)) x.property.1⟩

#print axioms chart_occurs
end Q473Plus.Effect.FiniteProof.Strat23Support
