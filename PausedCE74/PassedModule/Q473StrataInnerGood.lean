import Q473StrataOpenTransfer86
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked CategoryTheory AlgebraicGeometry MvPolynomial Strat22 Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

theorem chartOpenPrefixGood24 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E (q*g)).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E (q*g)).π) :
    Good (chartFamily E (q*g)) :=
  chartOpenTransfer78 E (q*g) g p j sq

theorem chartInnerGood24 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (b q g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E (q*g)).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E (q*g)).π) :
    Good (chartFamily (b :: E) (q*g)) :=
  chartPrefixGood24 E b (q*g) (chartOpenPrefixGood24 E q g p j sq)

#print axioms chartInnerGood24
end Q473Plus.Effect.FiniteProof.Strat23Support
