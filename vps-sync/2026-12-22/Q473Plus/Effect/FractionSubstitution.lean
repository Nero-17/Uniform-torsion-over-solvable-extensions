import Q473Plus.Effect.FractionArithmetic
namespace Q473Plus.Effect.Payload.FractionPair
open Atlas
variable {K F : Type} [Field K] [Field F] [Algebra K F] {m n : ℕ}

def subst (v : Fin m → FractionPair K n) : Formula K (Fin m) → FractionPair K n
  | .coeff a => coeff a
  | .var i => v i
  | .add p q => add (subst v p) (subst v q)
  | .sub p q => sub (subst v p) (subst v q)
  | .mul p q => mul (subst v p) (subst v q)

variable {x : Fin n → F} {y : Fin m → F} {v : Fin m → FractionPair K n}

theorem subst_rep (h : ∀ i, representsFraction x (v i) (y i)) (p : Formula K (Fin m)) :
    representsFraction x (subst v p) (chartExpression y p) := by
  induction p with
  | coeff a => exact coeff_rep x a
  | var i => exact h i
  | add _ _ hp hq => exact add_rep hp hq
  | sub _ _ hp hq => exact sub_rep hp hq
  | mul _ _ hp hq => exact mul_rep hp hq

def transport (test : Formula K (Fin n) → Bool) (v : Fin m → FractionPair K n)
    (p : FractionPair K m) : FractionPair K n :=
  div test (subst v p.1) (subst v p.2)

theorem transport_rep {test : Formula K (Fin n) → Bool} {p : FractionPair K m} {z : F}
    (hz : ∀ q, test q = true ↔ chartExpression x q = 0)
    (h : ∀ i, representsFraction x (v i) (y i)) (hp : representsFraction y p z) :
    representsFraction x (transport test v p) z := by
  rw [hp.2]
  exact div_rep hz (subst_rep h p.1) (subst_rep h p.2)
end Q473Plus.Effect.Payload.FractionPair

