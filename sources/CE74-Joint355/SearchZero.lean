import SearchQE
namespace Q473Plus.Effect.FiniteProof
open Payload Atlas Polynomial
namespace ZeroCode
abbrev Row := ℕ → ℚ
def mul (a b : Row) : Row :=
  fun n => ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, a i.1 * b i.2
def fieldRow : Coeff → Row
  | [] => fun _ => 0
  | z :: p => fun n => match n with
    | 0 => z.1 / (z.2 : ℚ)
    | k+1 => fieldRow p k

theorem fieldRow_spec (p : Coeff) : fieldRow p = (decodeCoeff p).coeff := by
  induction p with
  | nil => funext n; simp [fieldRow,decodeCoeff]
  | cons z p ih =>
    rw [show decodeCoeff (z :: p) = C (z.1 / (z.2 : ℚ)) + X * decodeCoeff p from rfl]
    funext n
    cases n <;> simp [fieldRow,ih,coeff_add,coeff_X_mul,coeff_C]

theorem fieldRow_bound (p : Coeff) : (decodeCoeff p).natDegree ≤ p.length := by
  induction p with
  | nil => simp [decodeCoeff]
  | cons z p ih =>
    rw [show decodeCoeff (z :: p) = C (z.1 / (z.2 : ℚ)) + X * decodeCoeff p from rfl]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · apply natDegree_mul_le.trans
      rw [natDegree_X,List.length_cons]
      omega

def row : Formula Coeff Empty → Row
  | .coeff p => fieldRow p
  | .var i => i.elim
  | .sub p q => row p - row q
  | .add p q => row p + row q
  | .mul p q => mul (row p) (row q)
def bound : Formula Coeff Empty → ℕ
  | .coeff p => p.length
  | .var i => i.elim
  | .sub p q | .add p q | .mul p q => bound p + bound q
noncomputable def poly : Formula Coeff Empty → Polynomial ℚ
  | .coeff p => decodeCoeff p
  | .var i => i.elim
  | .sub p q => poly p - poly q
  | .add p q => poly p + poly q
  | .mul p q => poly p * poly q

theorem row_spec (p : Formula Coeff Empty) : row p = (poly p).coeff := by
  induction p with
  | coeff c => exact fieldRow_spec c
  | var i => exact i.elim
  | sub p q hp hq => funext n; simp [row,poly,hp,hq]
  | add p q hp hq => funext n; simp [row,poly,hp,hq]
  | mul p q hp hq => funext n; simp only [row,poly,hp,hq,mul,coeff_mul]

theorem bound_spec (p : Formula Coeff Empty) : (poly p).natDegree ≤ bound p := by
  induction p with
  | coeff c => exact fieldRow_bound c
  | var i => exact i.elim
  | sub p q hp hq =>
    exact (natDegree_sub_le _ _).trans (max_le (by simp only [bound]; omega) (by simp only [bound]; omega))
  | add p q hp hq =>
    exact (natDegree_add_le _ _).trans (max_le (by simp only [bound]; omega) (by simp only [bound]; omega))
  | mul p q hp hq => exact natDegree_mul_le.trans (Nat.add_le_add hp hq)

theorem eval_spec {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω]
    (α : L) (p : Formula Coeff Empty) :
    MvPolynomial.aeval (Empty.elim : Empty → Ω) (p.poly (Payload.value α)) =
      algebraMap L Ω (aeval α (poly p)) := by
  induction p with
  | coeff c => simp [Formula.poly,poly,decode_value]
  | var i => exact i.elim
  | sub p q hp hq => simp [Formula.poly,poly,hp,hq]
  | add p q hp hq => simp [Formula.poly,poly,hp,hq]
  | mul p q hp hq => simp [Formula.poly,poly,hp,hq]
end ZeroCode
end Q473Plus.Effect.FiniteProof
