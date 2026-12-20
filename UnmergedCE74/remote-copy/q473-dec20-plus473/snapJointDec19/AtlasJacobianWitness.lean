import AtlasJacobianEncode
import AtlasJacobianReverse

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload

theorem jacWitness {b : ℕ} (E : List (Formula ℂ (Fin b)))
    (sm : Algebra.Smooth ℂ (MvPolynomial (Fin b) ℂ ⧸ equationIdeal E)) :
    ∃ (G : Fin b → Formula ℂ (Fin b))
      (B : Fin E.length → Fin E.length → Fin E.length → Formula ℂ (Fin b))
      (C : Fin b → Fin E.length → Formula ℂ (Fin b)),
      (∀ j, ((E.get j).substitute G).poly id =
        ∑ u, ∑ v, (B j u v).poly id * ((E.get u).poly id * (E.get v).poly id)) ∧
      ∀ i, (Formula.sub (G i) (.var i)).poly id =
        ∑ u, (C i u).poly id * (E.get u).poly id := by
  obtain ⟨G, hq, hx⟩ := (smooth_generators E).mp sm
  obtain ⟨B, C, hB, hC⟩ := jacobianReverse E G hq hx
  choose P hp using fun j u v => jacPolynomialFormula (B j u v)
  choose Q hq' using fun i u => jacPolynomialFormula (C i u)
  refine ⟨G, P, Q, ?_, ?_⟩
  · simpa only [hp] using hB
  · simpa only [hq'] using hC

#print axioms jacWitness
end Q473Plus.Effect.Atlas.Query
