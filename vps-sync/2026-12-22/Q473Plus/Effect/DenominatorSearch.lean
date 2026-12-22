import Q473Plus.Effect.PortalCode
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {n : ℕ}
  (x : J → Fin n → S) (A : J → Subalgebra K S) (h t : J → Sˣ) (i : J)

abbrev DenCode (K J : Type) (n : ℕ) :=
  ℕ × Formula K (Fin n) × (J → Formula K (Fin n) × ℕ × Formula K (Fin n))

def denominatorSpec (f : Sˣ) (d : ℕ) : Prop :=
  ∃ ratios : ∀ q, (f : S) * (h q : S)^d ∈ A q,
    IsUnit (⟨_,ratios i⟩ : A i) ∧
    ∀ q, (t i:S)/(t q:S) ∈ Algebra.adjoin K (insert (((f:S)*(h q:S)^d)⁻¹) (A q : Set S))

def denValue (c : DenCode K J n) : S :=
  chartExpression (x i) (c.2.2 i).1 / (h i : S)^c.1

variable [Fintype J] [DecidableEq J] [Encodable K] [DecidableEq S]

def denCheck (c : DenCode K J n) : Bool := decide
  (denValue (K := K) x h i c ≠ 0 ∧
   chartExpression (x i) (c.2.2 i).1 * chartExpression (x i) c.2.1 = 1 ∧
   ∀ q, chartExpression (x q) (c.2.2 q).1 = denValue x h i c * (h q:S)^c.1 ∧
     chartExpression (x q) (c.2.2 q).2.2 =
       ((t i:S)/(t q:S)) * (chartExpression (x q) (c.2.2 q).1)^(c.2.2 q).2.1)

set_option maxHeartbeats 800000 in
def searchDenominator [Encodable J] (coord : ∀ q, A q = Algebra.adjoin K (Set.range (x q)))
    (ok : ∃ f d, denominatorSpec A h t i f d) :
    {p : Sˣ × ℕ // denominatorSpec A h t i p.1 p.2} := by
  let decode := fun k => (Encodable.decode (α := DenCode K J n) k).getD
    (0,.coeff 0,fun _ => (.coeff 0,0,.coeff 0))
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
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
  let sol := certificate decode onto (denCheck x h t i) hit
  let c := sol.val
  have hc : denCheck x h t i c = true := sol.property
  simp only [denCheck,decide_eq_true_eq] at hc
  let f := Units.mk0 (denValue x h i c) hc.1
  have r (q) : (f:S)*(h q:S)^c.1 ∈ A q := by
    rw [show (f:S) = denValue x h i c from rfl,← (hc.2.2 q).1]
    exact expression_mem _ _ (coord q) _
  refine ⟨(f,c.1),r,?_,?_⟩
  · refine isUnit_iff_exists_inv.mpr ⟨⟨_,expression_mem _ _ (coord i) c.2.1⟩,Subtype.ext ?_⟩
    change denValue x h i c * (h i:S)^c.1 * chartExpression (x i) c.2.1 = 1
    rw [← (hc.2.2 i).1];exact hc.2.1
  · intro q
    let b := (f:S)*(h q:S)^c.1
    let C := Algebra.adjoin K (insert b⁻¹ (A q:Set S))
    let k := (c.2.2 q).2.1
    have mem : ((t i:S)/(t q:S))*b^k ∈ A q := by
      change ((t i:S)/(t q:S))*(denValue x h i c * (h q:S)^c.1)^k ∈ A q
      rw [← (hc.2.2 q).1,show k = (c.2.2 q).2.1 from rfl,← (hc.2.2 q).2]
      exact expression_mem _ _ (coord q) _
    have nz : b ≠ 0 := mul_ne_zero f.ne_zero (pow_ne_zero _ (h q).ne_zero)
    have hm := C.mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ mem))
      (C.pow_mem (Algebra.subset_adjoin (Set.mem_insert b⁻¹ _)) k)
    rw [mul_assoc,← mul_pow,mul_inv_cancel₀ nz,one_pow,mul_one] at hm
    exact hm
end Q473Plus.Effect.Payload
