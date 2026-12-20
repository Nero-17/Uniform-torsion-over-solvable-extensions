import NumericUni
import Q473Plus.Effect.ZeroCheck

namespace Q473Plus.Effect.Payload
open Atlas
variable {K : Type} [Field K] {n : ℕ}

def numericUniPower (K : Type) [Field K] (k : Fin n) : ℕ → Formula K (Fin n)
  | 0 => .coeff 1
  | m+1 => .mul (numericUniPower K k m) (.var k)

theorem numericUniPower_poly (k : Fin n) (m : ℕ) :
    (numericUniPower K k m).poly id = (MvPolynomial.X k : MvPolynomial (Fin n) K)^m := by
  induction m with
  | zero => simp [numericUniPower, Formula.poly]
  | succ m ih => rw [numericUniPower, Formula.poly, ih, Formula.poly, pow_succ]

def numericUniFormula (c : ℕ → K) (a : ℕ) (k : Fin n) : Formula K (Fin n) :=
  (numericUniCode c a).foldr
    (fun t f => .add (.mul (.coeff t.2) (numericUniPower K k t.1)) f) (.coeff 0)

theorem numericUniFormula_poly (c : ℕ → K) (a : ℕ) (k : Fin n) :
    (numericUniFormula c a k).poly id =
      Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin n) K) (numericUni c a) := by
  unfold numericUniFormula numericUni
  induction numericUniCode c a with
  | nil => simp [Formula.poly]
  | cons t l ih =>
    rw [List.foldr_cons, Formula.poly, Formula.poly, Formula.poly, numericUniPower_poly,
      ih, List.map_cons, List.sum_cons, map_add, Polynomial.aeval_monomial]
    rfl

end Q473Plus.Effect.Payload
