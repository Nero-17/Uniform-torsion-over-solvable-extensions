import Q473HilbertChartScalar
import Q473HilbertSearchCode

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query Q473Plus.Effect.FiniteProof
open Q473Plus.Effect.FiniteProof.Extend19 Q473Plus.Effect.Degree

variable {K J : Type} [Field K] [NumberField K] [DecidableEq K]
    {n d : ℕ}

def chartOrbitHit (α : K) (table : ℕ → List ℚ) (a : Fin d → K)
    (E U : List (EquationCode J)) (xs : List (J × Fin d → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (solve : Query K Empty → Bool) : Bool :=
  xs.any fun x => runFieldChart α table d a E U [x] &&
    Query.checkOrbit solve 1 valid orbit (code x)

theorem chartOrbitHit_iff [Algebra K ℂ] [Encodable K]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E U : List (EquationCode J)) (xs : List (J × Fin d → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n) :
    chartOrbitHit α table a E U xs valid orbit code
        (fieldDecision decideAtlas α field rep) = true ↔
      ∃ x ∈ xs,
        ((∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
          ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0) ∧
         (∀ s ∈ U, ¬ ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
          ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0)) ∧
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
          (Empty.elim : Empty → ℂ) := by
  unfold chartOrbitHit
  rw [List.any_eq_true]
  apply exists_congr
  intro x
  rw [Bool.and_eq_true, runFieldChart_iff]
  have h : Query.checkOrbit (fieldDecision decideAtlas α field rep)
      1 valid orbit (code x) = true ↔
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
        (Empty.elim : Empty → ℂ) :=
    fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
      (Query.orbitSentence 1 valid orbit (code x))
  rw [h]
  simp only [List.mem_singleton, exists_eq_left]

#print axioms chartOrbitHit_iff
end Q473Plus.Effect.Payload
