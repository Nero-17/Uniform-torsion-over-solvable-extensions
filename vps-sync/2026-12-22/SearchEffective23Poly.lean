import SearchFieldCode
namespace Q473Plus.Effect.FiniteProof
open Polynomial Payload Atlas ZeroCode

def vectorCode23 (v : List ℚ) : Coeff := v.map fun x => (x.num,x.den)

noncomputable def vectorPoly23 : List ℚ → Polynomial ℚ
  | [] => 0
  | x :: xs => C x + X * vectorPoly23 xs

theorem vectorDecode23 (v : List ℚ) : decodeCoeff (vectorCode23 v) = vectorPoly23 v := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    simp [vectorCode23, decodeCoeff, vectorPoly23, Rat.num_div_den] at ih ⊢
    rw [ih]

theorem vectorOps23 (v w : List ℚ) :
    fieldRow (vectorCode23 v) + fieldRow (vectorCode23 w) =
      (vectorPoly23 v + vectorPoly23 w).coeff ∧
    ZeroCode.mul (fieldRow (vectorCode23 v)) (fieldRow (vectorCode23 w)) =
      (vectorPoly23 v * vectorPoly23 w).coeff ∧
    fieldDegree (vectorCode23 v) = (vectorPoly23 v).natDegree := by
  simp only [fieldRow_spec, fieldDegree_spec, vectorDecode23]
  constructor
  · funext i
    simp only [Pi.add_apply, coeff_add]
  · constructor
    · funext i
      simp only [ZeroCode.mul, coeff_mul]
    · trivial

#print axioms vectorDecode23
#print axioms vectorOps23
end Q473Plus.Effect.FiniteProof
