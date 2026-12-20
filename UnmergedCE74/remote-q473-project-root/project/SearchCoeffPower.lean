import SearchExpand
namespace Q473Plus.Effect.FiniteProof
open Atlas Polynomial
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

def powCoeffs (zero one : R) (l : List (Formula R I)) : ℕ → List (Formula R I)
  | 0 => [.coeff one]
  | d+1 => mulCoeffs zero (powCoeffs zero one l d) l

theorem coeffPoly_pow (zero one : R) (c : R → F) (hzero : c zero = 0) (hone : c one = 1)
    (x : I → Ω) (l : List (Formula R I)) (d : ℕ) :
    coeffPoly c x (powCoeffs zero one l d) = (coeffPoly c x l)^d := by
  induction d with
  | zero => simp [powCoeffs,coeffPoly,Formula.poly,hone]
  | succ d ih => rw [powCoeffs,coeffPoly_mul zero c hzero,ih,pow_succ]

theorem coeffPoly_natDegree (c : R → F) (x : I → Ω) (l : List (Formula R I)) :
    (coeffPoly c x l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [coeffPoly]
  | cons a l ih =>
    rw [coeffPoly,List.length_cons]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [natDegree_C]; exact Nat.zero_le _
    · apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega
#print axioms coeffPoly_pow
#print axioms coeffPoly_natDegree
end Q473Plus.Effect.FiniteProof

