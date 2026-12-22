import SearchEffective23Poly
import SearchEffective23Closed

namespace Q473Plus.Effect.FiniteProof
open Payload Atlas Polynomial ZeroCode

def vectorTerm23 (v : List ℚ) : Formula Coeff Empty := .coeff (vectorCode23 v)

variable {L : Type} [Field L] [NumberField L] (α : L)
    (vectors : L → List ℚ) (ev : ∀ x, aeval α (vectorPoly23 (vectors x)) = x)

include ev in
theorem vectorEvaluation23 (x y : L) :
    aeval α (ZeroCode.poly (.add (vectorTerm23 (vectors x)) (vectorTerm23 (vectors y)))) = x + y ∧
    aeval α (ZeroCode.poly (.mul (vectorTerm23 (vectors x)) (vectorTerm23 (vectors y)))) = x * y := by
  simp only [ZeroCode.poly, vectorTerm23, vectorDecode23, map_add, map_mul, ev, and_self]

theorem vectorZeroTest23 (f : Coeff) (rep : Payload.Represents f α)
    (p : Formula Coeff Empty) :
    zeroFormula f p = true ↔ aeval α (ZeroCode.poly p) = 0 := by
  have mon : (decodeCoeff f).Monic := by
    rw [rep.1]
    exact minpoly.monic (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic α))
  rw [zeroFormula_divides23 f mon, rep.1]
  constructor
  · rintro ⟨q,hq⟩
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  · exact minpoly.dvd ℚ α

include ev in
theorem vectorOperationTests23 (f : Coeff) (rep : Payload.Represents f α) (x y : L) :
    (zeroFormula f (.add (vectorTerm23 (vectors x)) (vectorTerm23 (vectors y))) = true ↔ x + y = 0) ∧
    (zeroFormula f (.mul (vectorTerm23 (vectors x)) (vectorTerm23 (vectors y))) = true ↔ x * y = 0) := by
  obtain ⟨ha,hm⟩ := vectorEvaluation23 α vectors ev x y
  rw [vectorZeroTest23 α f rep, vectorZeroTest23 α f rep, ha, hm]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms vectorEvaluation23
#print axioms vectorZeroTest23
#print axioms vectorOperationTests23
end Q473Plus.Effect.FiniteProof
