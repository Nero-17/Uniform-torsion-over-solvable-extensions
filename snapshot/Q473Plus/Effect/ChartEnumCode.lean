import Q473Plus.Effect.FractionSubstitution
import Q473Plus.Effect.CommonPortal
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S : Type} [Field K] [Field S] [Algebra K S] [Encodable K] {n l : ℕ}

def chartEnumCode (G : Fin l → FractionPair K n) (k : ℕ) : FractionPair K n :=
  FractionPair.subst G ((Encodable.decode (α := Formula K (Fin l)) k).getD (.coeff 0))

theorem chartEnumCode_correct (x : Fin n → S) (A : Subalgebra K S) (g : Fin l → A)
    (G : Fin l → FractionPair K n) (h : ∀ i, representsFraction x (G i) (g i : S)) (k : ℕ) :
    representsFraction x (chartEnumCode G k) (chartEnum (K := K) (R := ↥A) g k : S) := by
  let p := (Encodable.decode (α := Formula K (Fin l)) k).getD (.coeff 0)
  change representsFraction x (FractionPair.subst G p) (A.val (chartExpression g p))
  rw [expression_map]
  exact FractionPair.subst_rep h p
end Q473Plus.Effect.Payload

