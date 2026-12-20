import Q473HilbertChartRun
import SearchRootScalars

namespace Q473Plus.Effect.FiniteProof.Extend19
open Degree

variable {K J : Type} [Field K] [DecidableEq K]

/-- The atoms are rational polynomials evaluated at the supplied field generator. -/
def chartAtoms [CharZero K] (α : K) (table : ℕ → List ℚ) (n : ℕ) : K :=
  (table n).foldr (fun q b => (q : K) + α * b) 0

def runFieldChart [CharZero K] (α : K) (table : ℕ → List ℚ) (d : ℕ)
    (a : Fin d → K) (E U : List (EquationCode J)) (xs : List (J × Fin d → K)) : Bool :=
  runChartHit (scalarValue (chartAtoms α table)) scalarProduct (scalarNat 1)
    (scalarSign 1) d a (E.map liftEquation) (U.map liftEquation) xs

theorem runFieldChart_iff [CharZero K] (α : K) (table : ℕ → List ℚ) (d : ℕ)
    (a : Fin d → K) (E U : List (EquationCode J)) (xs : List (J × Fin d → K)) :
    runFieldChart α table d a E U xs = true ↔
      ∃ x ∈ xs,
        (∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
          ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0) ∧
        (∀ s ∈ U, ¬ ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
          ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0) := by
  unfold runFieldChart
  rw [runChartHit_iff _ _ _ _ _ (scalarProduct_ok (chartAtoms α table))
    (by simp [scalarNat_ok]) (by simp [scalarSign_ok])]
  simp [liftEquation_ok]

#print axioms runFieldChart_iff
end Q473Plus.Effect.FiniteProof.Extend19
