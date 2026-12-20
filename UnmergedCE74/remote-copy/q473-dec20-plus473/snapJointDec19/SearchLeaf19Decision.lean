import SearchLeaf19Compute
import SearchHitValidFinished

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Degree Payload
variable {K Ω J : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [Infinite Ω] [IsAlgClosed Ω] [Finite J] {d r : ℕ}

theorem coefficient_scan (α : K) (f : Coeff) (rep : Payload.Represents f α)
    (enc : ℕ → K) (e : J × Fin d ≃ Fin r)
    (E : List (EquationCode (Fin d ⊕ J × Fin d))) (g : EquationCode (Fin d ⊕ J × Fin d))
    (L : List (MvPolynomial J K))
    (he : E.map (decodeEquation enc) = rootEquations L d)
    (hg : decodeEquation enc g = separableOpen K J d)
    (dim : ∀ a : Fin d → Ω, Ring.KrullDimLE 0
      (MvPolynomial (Option (J × Fin d)) Ω ⧸
        Ideal.span (fibre_equations (rootEquations L d) (separableOpen K J d) a))) :
    let test := runCutLeaf (0 : K) 1 enc e E g (fieldDecision decideAtlas α f rep)
    ∃ hit : (∃ b, test b = true),
      Degree.familyBound (coefficientFamily {p | p ∈ L} d) (scanCut test hit) := by
  have correct : ∀ q, fieldDecision decideAtlas α f rep q = true ↔
      Atlas.Query.holds id q (Empty.elim : Empty → Ω) :=
    fieldDecision_correct decideAtlas α f rep decideAtlas_correct
  obtain ⟨h,bound⟩ := cutLeaf_compute enc e E g L he hg _ correct dim
  exact ⟨h,cut_bound _ _ bound⟩

#print axioms coefficient_scan
end Q473Plus.Effect.FiniteProof.Leaf19
