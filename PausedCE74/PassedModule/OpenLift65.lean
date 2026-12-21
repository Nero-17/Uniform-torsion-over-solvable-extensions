import Q473StrataOpenMap24
import Q473StrataInnerGood
import Mathlib.AlgebraicGeometry.OpenImmersion
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open CategoryTheory AlgebraicGeometry MvPolynomial Payload Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem chartOpenLift65 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (loc : letI := (chartOpenMap24 E q g).toRingHom.toAlgebra
           IsLocalization.Away (Ideal.Quotient.mk (chartIdeal E g) (rename some q))
             (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g))) :
    Good (chartFamily E (q*g)) := by
  letI := (chartOpenMap24 E q g).toRingHom.toAlgebra
  letI : IsLocalization.Away (Ideal.Quotient.mk (chartIdeal E g) (rename some q))
      (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g)) := loc
  let j := Spec.map (CommRingCat.ofHom (chartOpenMap24 E q g).toRingHom)
  haveI : IsOpenImmersion j := by
    exact IsOpenImmersion.of_isLocalization
      (S := MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g))
      (Ideal.Quotient.mk (chartIdeal E g) (rename some q))
  exact chartOpenPrefixGood24 E q g p j (chartOpenMapSquare24 E q g)
#print axioms chartOpenLift65
end Q473Plus.Effect.FiniteProof.Strat23Support
