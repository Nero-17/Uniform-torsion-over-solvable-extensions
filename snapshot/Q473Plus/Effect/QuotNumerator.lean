import Q473Plus.Effect.ChartChain
namespace Q473Plus.Effect.Payload
open Atlas
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}

def formulaPartial (i : Fin n) : Formula K (Fin n) → Formula K (Fin n)
  | .coeff _ => .coeff 0
  | .var j => .coeff (if i = j then 1 else 0)
  | .add u v => .add (formulaPartial i u) (formulaPartial i v)
  | .sub u v => .sub (formulaPartial i u) (formulaPartial i v)
  | .mul u v => .add (.mul u (formulaPartial i v)) (.mul v (formulaPartial i u))

theorem formulaPartial_eval (x : Fin n → F) (i : Fin n) (p : Formula K (Fin n)) :
    chartExpression x (formulaPartial i p) = chartPartial x i p := by
  induction p <;> simp_all [formulaPartial,chartExpression,chartPartial,apply_ite]

def quotNumerator (i : Fin n) (p q : Formula K (Fin n)) : Formula K (Fin n) :=
  .sub (.mul q (formulaPartial i p)) (.mul p (formulaPartial i q))

theorem quotNumerator_eval (x : Fin n → F) (i : Fin n) (p q : Formula K (Fin n))
    (h : chartExpression x q ≠ 0) :
    chartExpression x (quotNumerator i p q) = chartQuotPartial x i p q * chartExpression x q ^ 2 := by
  simp only [quotNumerator,chartExpression,formulaPartial_eval,chartQuotPartial]
  rw [mul_right_comm,← mul_pow,inv_mul_cancel₀ h,one_pow,one_mul]
end Q473Plus.Effect.Payload

