import Q473Plus.Effect.PrimitiveCode
namespace Q473Plus.Effect.Payload
open Atlas
abbrev Poly := List (List ℕ × Coeff)
variable {K L : Type} [Field K] [Field L] {n : ℕ}

def eval (β : L) (xs : List L) (p : Poly) : L :=
  (p.map fun z => value β z.2 * (z.1.map (fun i => xs[i]?.getD 0)).prod).sum

def product [NumberField K] [DecidableEq K] (α : K)
    (gen : IntermediateField.adjoin ℚ {α} = ⊤) (p q : Poly) : Poly :=
  p.flatMap fun a => q.map fun b =>
    (a.1 ++ b.1,(encode α gen (value α a.2 * value α b.2)).val)

theorem eval_append (β : L) (xs : List L) (p q : Poly) :
    eval β xs (p ++ q) = eval β xs p + eval β xs q := by simp [eval]

variable [NumberField K] [DecidableEq K] (α : K)
    (gen : IntermediateField.adjoin ℚ {α} = ⊤) [Algebra K L]

theorem eval_product (xs : List L) (p q : Poly) :
    eval (algebraMap K L α) xs (product α gen p q) =
    eval (algebraMap K L α) xs p * eval (algebraMap K L α) xs q := by
  induction p with
  | nil => simp [product,eval]
  | cons a p ih =>
    rw [show product α gen (a::p) q = product α gen [a] q ++ product α gen p q by simp [product],
      eval_append,ih,show a::p = [a] ++ p by rfl,eval_append,add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [product,eval]
    | cons b q ih =>
      simp only [product,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons] at ih ⊢
      simp only [eval,List.map_cons,List.sum_cons,List.map_append,List.prod_append,List.map_nil,List.sum_nil,add_zero] at ih ⊢
      rw [ih,mul_add]
      simp only [value_map,(encode α gen _).property,map_mul]
      ring

def compile : Formula K (Fin n) → Poly
  | .coeff a => [([],(encode α gen a).val)]
  | .var i => [([i.val],(encode α gen 1).val)]
  | .add a b => compile a ++ compile b
  | .sub a b => compile a ++ product α gen [([],(encode α gen (-1)).val)] (compile b)
  | .mul a b => product α gen (compile a) (compile b)

theorem eval_compile (x : Fin n → L) (p : Formula K (Fin n)) :
    eval (algebraMap K L α) (List.ofFn x) (compile α gen p) = chartExpression x p := by
  induction p with
  | coeff a => simp [(encode α gen a).property,compile,eval,chartExpression,value_map]
  | var i => simp [(encode α gen 1).property,compile,eval,chartExpression,value_map,List.getElem?_ofFn,i.isLt]
  | add a b ha hb => rw [compile,eval_append,ha,hb,chartExpression]
  | mul a b ha hb => rw [compile,eval_product,ha,hb,chartExpression]
  | sub a b ha hb =>
    rw [compile,eval_append,eval_product,ha,hb,chartExpression]
    simp [(encode α gen (-1)).property,eval,value_map,sub_eq_add_neg]
end Q473Plus.Effect.Payload
