import SearchZeroReduce
namespace Q473Plus.Effect.FiniteProof
open Payload Atlas Polynomial ZeroCode
def zeroFormula (field : Coeff) (p : Formula Coeff Empty) : Bool :=
  ZeroCode.reduce (fieldRow field) (deg (fieldRow field) field.length)
    (ZeroCode.bound p + 1) (ZeroCode.row p)

theorem zeroFormula_correct {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω]
    (α : L) (field : Coeff) (rep : Payload.Represents field α) (p : Formula Coeff Empty) :
    zeroFormula field p = true ↔
      MvPolynomial.aeval (Empty.elim : Empty → Ω) (p.poly (Payload.value α)) = 0 := by
  have mon : (decodeCoeff field).Monic := by
    rw [rep.1]
    exact minpoly.monic ((IsAlgebraic.of_finite ℚ α).isIntegral)
  have small (n : ℕ) (h : (decodeCoeff field).natDegree + (ZeroCode.bound p + 1) ≤ n) :
      (ZeroCode.poly p).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt ((bound_spec p).trans_lt (by omega))
  rw [zeroFormula,fieldRow_spec,row_spec,deg_spec _ _ (fieldRow_bound field) mon.ne_zero,
    reduce_spec _ mon _ _ small,rep.1,eval_spec,map_eq_zero_iff _ (algebraMap L Ω).injective]
  constructor
  · rintro ⟨q,hq⟩
    rw [hq,map_mul,minpoly.aeval,zero_mul]
  · exact fun h => minpoly.dvd ℚ α h
#print axioms zeroFormula_correct
end Q473Plus.Effect.FiniteProof
