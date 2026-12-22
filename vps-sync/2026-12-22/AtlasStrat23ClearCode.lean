import AtlasStrat23Clear
import AtlasStrat23DenomCode

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial Atlas Atlas.Query Extend19 Payload Payload.GeometricFamily
variable {K B T : Type} [Field K]

theorem clearChartCode (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (enc : ℕ → K) (surj : Function.Surjective enc)
    (s : MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) :
    ∃ (n : ℕ) (q : EquationCode (B ⊕ T)),
      originalMap E g g ^ n * s = originalMap E g (decodeEquation enc q) ∧
      (s ≠ 0 → decodeEquation enc q ≠ 0) ∧
      ∀ I : Ideal (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g),
        s ∈ I ↔ originalMap E g (decodeEquation enc q) ∈ I := by
  obtain ⟨n,p,hp⟩ := clearChartElement E g s
  obtain ⟨q,hq⟩ := Extend19.encodeEquation enc surj p
  refine ⟨n,q,?_⟩
  rw [hq]
  exact hp

#print axioms clearChartCode
end Q473Plus.Effect.FiniteProof.Strat23Support
