import Q473Plus.Effect.PortalTransfer
namespace Q473Plus.Effect
open Atlas
variable {K S : Type} [Field K] [Field S] [Algebra K S] {l : ℕ}

theorem expression_mem (x : Fin l → S) (B : Subalgebra K S)
    (coord : B = Algebra.adjoin K (Set.range x)) (p : Formula K (Fin l)) :
    chartExpression x p ∈ B := by
  induction p with
  | coeff a => exact B.algebraMap_mem a
  | var i => rw [coord]; exact Algebra.subset_adjoin ⟨i,rfl⟩
  | add a b ha hb => exact B.add_mem ha hb
  | sub a b ha hb => exact B.sub_mem ha hb
  | mul a b ha hb => exact B.mul_mem ha hb

def portalCode [DecidableEq S] [Encodable K] (x : Fin l → S) (B : Subalgebra K S)
    (coord : B = Algebra.adjoin K (Set.range x)) (u : B) (nu : (u : S) ≠ 0)
    (w : S) (hw : w ∈ openRing B u) :
    Σ m : ℕ, {p : Formula K (Fin l) // chartExpression x p = w * (u : S)^(m+1) ∧
      w * (u : S)^m ∈ B} := by
  let decode := fun k => (Encodable.decode (α := ℕ × Formula K (Fin l)) k).getD (0,.coeff 0)
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
  let check := fun z : ℕ × Formula K (Fin l) =>
    decide (chartExpression x z.2 = w * (u : S)^z.1)
  have hit : ∃ z, check z = true := by
    obtain ⟨m,hm⟩ := (clear_principal B _ u.property nu w hw).exists
    obtain ⟨a,ha⟩ := expressionCode x _ (show w * (u : S)^m ∈ Algebra.adjoin K (Set.range x) by
      rw [← coord]; exact hm)
    exact ⟨(m,a),decide_eq_true ha⟩
  let sol := certificate decode onto check hit
  have e : chartExpression x sol.val.2 = w * (u : S)^sol.val.1 := of_decide_eq_true sol.property
  have mem : w * (u : S)^sol.val.1 ∈ B := e ▸ expression_mem x B coord sol.val.2
  let r := expressionCode x u.val (by rw [← coord];exact u.property)
  refine ⟨sol.val.1,.mul sol.val.2 r.val,?_,mem⟩
  rw [chartExpression,e,r.property,pow_succ,mul_assoc]
end Q473Plus.Effect
