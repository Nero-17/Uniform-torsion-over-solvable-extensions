import SearchLeaf19Decision
import SearchRootScalars
import SearchRootResidue
import SearchRootOpen

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Degree Payload
variable {K Ω J : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [Infinite Ω] [IsAlgClosed Ω] [Finite J] {d r : ℕ}

theorem input_scan (α : K) (f : Coeff) (rep : Payload.Represents f α)
    (c : ℕ → K) (e : J × Fin d ≃ Fin r) (E : List (EquationCode J))
    (dim : ∀ a : Fin d → Ω, Ring.KrullDimLE 0
      (MvPolynomial (Option (J × Fin d)) Ω ⧸
        Ideal.span (fibre_equations (rootEquations (E.map (decodeEquation c)) d)
          (separableOpen K J d) a))) :
    let test := runCutLeaf (0 : K) 1 (scalarValue c) e
      (equationsU scalarProduct (scalarNat 1) (scalarSign 1) d (E.map liftEquation))
      (openU J scalarProduct scalarNat scalarSign d) (fieldDecision decideAtlas α f rep)
    ∃ hit : (∃ b, test b = true),
      Degree.familyBound (coefficientFamily {p | p ∈ E.map (decodeEquation c)} d)
        (scanCut test hit) := by
  refine coefficient_scan α f rep (scalarValue c) e _ _ _ ?_ ?_ dim
  · rw [decodeEquationsU (scalarValue c) scalarProduct (scalarNat 1) (scalarSign 1) d
      (scalarProduct_ok c) (by simp [scalarNat_ok]) (by simp [scalarSign_ok])]
    simp only [List.map_map,Function.comp_def,liftEquation_ok]
  · exact decodeOpenU (scalarValue c) scalarProduct scalarNat scalarSign
      (scalarProduct_ok c) (scalarNat_ok c) (scalarSign_ok c) d

#print axioms input_scan
end Q473Plus.Effect.FiniteProof.Leaf19
