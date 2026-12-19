import Q473Plus.Effect.DenominatorSearch
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {n : ℕ}
  [Fintype J] [Encodable K] [Encodable J]

def scanDenCode (check : DenCode K J n → Bool) (hit : ∃ c, check c = true) :
    {c // check c = true} := by
  let decode := fun k => (Encodable.decode (α := DenCode K J n) k).getD
    (0,.coeff 0,fun _ => (.coeff 0,0,.coeff 0))
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
  exact certificate decode onto check hit

variable [DecidableEq S] (x : J → Fin n → S) (A : J → Subalgebra K S)
  (h t : J → Sˣ) (i : J) (coord : ∀ q, A q = Algebra.adjoin K (Set.range (x q)))
  (ok : ∃ f d, denominatorSpec A h t i f d)

include coord ok in
set_option maxHeartbeats 800000 in
theorem scanDenCode_agrees (check : DenCode K J n → Bool)
    (eq : check = denCheck x h t i) :
    ∃ hit : ∃ c, check c = true, let c := (scanDenCode check hit).val
      (searchDenominator x A h t i coord ok).val.2 = c.1 ∧
      ((searchDenominator x A h t i coord ok).val.1:S) = denValue x h i c ∧
      ∀ q, chartExpression (x q) (c.2.2 q).1 = denValue x h i c * (h q:S)^c.1 := by
  subst check
  have hit : ∃ c : DenCode K J n, denCheck x h t i c = true := by
    obtain ⟨f,d,r,u,o⟩ := ok
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp u
    have inv : (f:S)*(h i:S)^d * (v:S) = 1 := congrArg Subtype.val hv
    let p := expressionCode (x i) v.val (by rw [← coord];exact v.property)
    let b := fun q => expressionCode (x q) ((f:S)*(h q:S)^d) (by rw [← coord];exact r q)
    choose k hk using fun q => (clear_principal (A q) _ (r q)
      (mul_ne_zero f.ne_zero (pow_ne_zero _ (h q).ne_zero)) _ (o q)).exists
    let w := fun q => expressionCode (x q) (((t i:S)/(t q:S))*((f:S)*(h q:S)^d)^k q)
      (by rw [← coord];exact hk q)
    let c : DenCode K J n := (d,p.val,fun q => ((b q).val,k q,(w q).val))
    have val : denValue x h i c = f := by
      change chartExpression (x i) (b i).val / (h i:S)^d = _
      rw [(b i).property]; exact mul_div_cancel_right₀ _ (pow_ne_zero _ (h i).ne_zero)
    refine ⟨c,?_⟩
    simp only [denCheck,decide_eq_true_eq,val,c]
    refine ⟨f.ne_zero,?_,fun q => ⟨(b q).property,?_⟩⟩
    · rw [(b i).property,p.property]; exact inv
    · rw [(b q).property]; exact (w q).property
  refine ⟨hit,rfl,rfl,?_⟩
  have hc := (scanDenCode (denCheck x h t i) hit).property
  simp only [denCheck,decide_eq_true_eq] at hc
  exact fun q => (hc.2.2 q).1

end Q473Plus.Effect.Payload
