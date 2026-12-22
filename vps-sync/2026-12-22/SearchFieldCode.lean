import SearchZeroReduce
namespace Q473Plus.Effect.FiniteProof
open Polynomial Payload ZeroCode

def fieldDegree (f : Coeff) := deg (fieldRow f) f.length
def fieldLeading (f : Coeff) := fieldRow f (fieldDegree f)
def fieldMonic (f : Coeff) : Bool := decide (fieldLeading f = 1)
def fieldNonzero (f : Coeff) : Bool := decide (fieldLeading f ≠ 0)
def fieldPositive (f : Coeff) : Bool := decide (0 < fieldDegree f)
def fieldShape (f : Coeff) : Bool := fieldMonic f && fieldNonzero f && fieldPositive f

theorem fieldDegree_spec (f : Coeff) : fieldDegree f = (decodeCoeff f).natDegree := by
  rw [fieldDegree,fieldRow_spec]
  by_cases h : decodeCoeff f = 0
  · rw [h]
    simp [deg]
  exact deg_spec _ _ (fieldRow_bound f) h

theorem fieldLeading_spec (f : Coeff) : fieldLeading f = (decodeCoeff f).leadingCoeff := by
  rw [fieldLeading,fieldDegree_spec,fieldRow_spec,coeff_natDegree]

theorem fieldMonic_spec (f : Coeff) : fieldMonic f = true ↔ (decodeCoeff f).Monic := by
  rw [fieldMonic,decide_eq_true_eq,fieldLeading_spec,Monic]

theorem fieldNonzero_spec (f : Coeff) : fieldNonzero f = true ↔ decodeCoeff f ≠ 0 := by
  rw [fieldNonzero,decide_eq_true_eq,fieldLeading_spec,leadingCoeff_ne_zero]

theorem fieldPositive_spec (f : Coeff) : fieldPositive f = true ↔ 0 < (decodeCoeff f).natDegree := by
  rw [fieldPositive,decide_eq_true_eq,fieldDegree_spec]

theorem fieldShape_spec (f : Coeff) : fieldShape f = true ↔
    (decodeCoeff f).Monic ∧ decodeCoeff f ≠ 0 ∧ 0 < (decodeCoeff f).natDegree := by
  simp only [fieldShape,Bool.and_eq_true,fieldMonic_spec,fieldNonzero_spec,
    fieldPositive_spec,and_assoc]

theorem fieldShape_of_rep {L : Type} [Field L] [NumberField L] {α : L} {f : Coeff}
    (rep : Payload.Represents f α) : fieldShape f = true := by
  rw [fieldShape_spec,rep.1]
  have hi := IsIntegral.of_finite ℚ α
  exact ⟨minpoly.monic hi,(minpoly.monic hi).ne_zero,minpoly.natDegree_pos hi⟩
#print axioms fieldShape_spec
#print axioms fieldShape_of_rep
end Q473Plus.Effect.FiniteProof
