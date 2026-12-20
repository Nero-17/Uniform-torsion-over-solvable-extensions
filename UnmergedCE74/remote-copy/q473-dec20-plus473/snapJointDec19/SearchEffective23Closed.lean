import SearchBasic
namespace Q473Plus.Effect.FiniteProof
open Payload Atlas Polynomial ZeroCode

theorem zeroFormula_divides23 (field : Coeff) (mon : (decodeCoeff field).Monic)
    (p : Formula Coeff Empty) :
    zeroFormula field p = true ↔ decodeCoeff field ∣ ZeroCode.poly p := by
  have small (n : ℕ) (h : (decodeCoeff field).natDegree + (ZeroCode.bound p + 1) ≤ n) :
      (ZeroCode.poly p).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt ((bound_spec p).trans_lt (by omega))
  rw [zeroFormula,fieldRow_spec,row_spec,deg_spec _ _ (fieldRow_bound field) mon.ne_zero,
    reduce_spec _ mon _ _ small]

theorem closedCode_eq23 (f g : Coeff) (mon : (decodeCoeff f).Monic)
    (same : decodeCoeff f = decodeCoeff g) :
    decideAtlas f = decideAtlas g := by
  have hg : (decodeCoeff g).Monic := same ▸ mon
  have he : zeroFormula f = zeroFormula g := by
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [zeroFormula_divides23 f mon, zeroFormula_divides23 g hg, same]
  funext q
  unfold decideAtlas decideClosed
  rw [he]

#print axioms zeroFormula_divides23
#print axioms closedCode_eq23
end Q473Plus.Effect.FiniteProof
