import Q473Plus.Effect.CommonPortal
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ}

def expressionScan [Encodable K] (check : Formula K (Fin n) → Bool)
    (hit : ∃ p, check p = true) : Formula K (Fin n) := by
  let decode := fun k => (Encodable.decode (α := Formula K (Fin n)) k).getD (.coeff 0)
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by simp [decode]⟩
  exact (certificate decode onto check hit).val

theorem expressionCheck_agrees [DecidableEq S] [Encodable K] (x : Fin n → S)
    (y : S) (hy : y ∈ Algebra.adjoin K (Set.range x))
    (check : Formula K (Fin n) → Bool)
    (eq : check = fun p => decide (chartExpression x p = y)) :
    ∃ hit : ∃ p, check p = true, (expressionCode x y hy).val = expressionScan check hit := by
  subst check
  have hit : ∃ p : Formula K (Fin n), decide (chartExpression x p = y) = true :=
    ⟨(expressionCode x y hy).val,decide_eq_true (expressionCode x y hy).property⟩
  exact ⟨hit,rfl⟩
end Q473Plus.Effect.Payload

