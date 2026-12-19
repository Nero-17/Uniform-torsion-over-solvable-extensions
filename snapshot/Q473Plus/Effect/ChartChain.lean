import Q473Plus.Effect.FormulaJacobian
import Mathlib.RingTheory.Kaehler.Basic
namespace Q473Plus.Effect.Payload
open Atlas KaehlerDifferential
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}

theorem chart_chain (x : Fin n → F) (p : Formula K (Fin n)) :
    D K F (chartExpression x p) = ∑ i, chartPartial x i p • D K F (x i) := by
  induction p with
  | coeff a => simp [chartExpression,chartPartial]
  | var j => simp [chartExpression,chartPartial,ite_smul]
  | add a b ha hb => simp only [chartExpression,chartPartial,map_add,ha,hb,add_smul,Finset.sum_add_distrib]
  | sub a b ha hb => simp only [chartExpression,chartPartial,map_sub,ha,hb,sub_smul,Finset.sum_sub_distrib]
  | mul a b ha hb =>
    simp only [chartExpression,chartPartial,Derivation.leibniz,ha,hb,add_smul,
      Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

def chartQuotPartial (x : Fin n → F) (i : Fin n) (p q : Formula K (Fin n)) : F :=
  (chartExpression x q)⁻¹ ^ 2 *
    (chartExpression x q * chartPartial x i p - chartExpression x p * chartPartial x i q)

theorem chart_chain_div (x : Fin n → F) (p q : Formula K (Fin n)) :
    D K F (chartExpression x p / chartExpression x q) =
      ∑ i, chartQuotPartial x i p q • D K F (x i) := by
  rw [Derivation.leibniz_div,chart_chain x p,chart_chain x q]
  simp only [chartQuotPartial,Finset.smul_sum,smul_sub,← smul_smul,sub_smul,Finset.sum_sub_distrib]
end Q473Plus.Effect.Payload

