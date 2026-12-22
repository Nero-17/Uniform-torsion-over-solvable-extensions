import Q473Plus.Effect.PolynomialPayload
namespace Q473Plus.Effect.Payload
open Atlas
abbrev Clause := ℕ × List Poly × List Poly × List Poly
abbrev Recipe := List Clause
variable {K L R : Type} [Field K] [Field L] [CommRing R] {n d : ℕ}
def clauseEval (β : L) (xs : List L) (c : Clause) : Set (List L) :=
  {zs | ∃ ys : List L, ys.length = c.1 ∧
    (∀ p ∈ c.2.1, eval β (xs ++ ys) p = 0) ∧
    (∀ p ∈ c.2.2.1, eval β (xs ++ ys) p ≠ 0) ∧
    zs = c.2.2.2.map (eval β (xs ++ ys))}
def recipeEval (β : L) (xs : List L) (r : Recipe) : Set (List L) :=
  {zs | ∃ c ∈ r, zs ∈ clauseEval β xs c}

def evaluateRing [Algebra K R] (α : K) (xs : List R) (p : Poly) : R :=
  (p.map fun z => algebraMap K R (value α z.2) * (z.1.map (fun i => xs[i]?.getD 0)).prod).sum

theorem evaluateRing_map [Algebra K R] [Algebra K L] (α : K) (xs : List R) (p : Poly)
    (v : R →ₐ[K] L) :
    v (evaluateRing α xs p) = eval (algebraMap K L α) (xs.map v) p := by
  simp only [evaluateRing,eval,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,map_mul,AlgHom.commutes,value_map,map_list_prod,List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,List.getElem?_map]
  cases xs[i]? <;> simp

variable [NumberField K] [DecidableEq K] [Algebra K L] (α : K)
    (gen : IntermediateField.adjoin ℚ {α} = ⊤)

def recipe (f : Fin d → Formula K (Fin n)) : Recipe :=
  [(0,[],[],List.ofFn fun i => compile α gen (f i))]

theorem recipe_eval (x : Fin n → L) (f : Fin d → Formula K (Fin n)) :
    recipeEval (algebraMap K L α) (List.ofFn x) (recipe α gen f) =
      {List.ofFn fun i => chartExpression x (f i)} := by
  ext zs
  simp [recipeEval,recipe,clauseEval,List.map_ofFn,Function.comp_def,eval_compile]
end Q473Plus.Effect.Payload
