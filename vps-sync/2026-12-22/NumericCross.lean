import NumericGraph
import Q473Plus.Effect.AffineEdgeGiven
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {m n : ℕ}

def numericCross (g : Fin n → Formula K (Fin m)) (a : Fin n) :
    List (Fin n) → Query K (Fin m ⊕ Fin n)
  | [] => .atom (.zero (.coeff 0))
  | i :: rest => .both (.atom (.zero (.sub (.mul ((g a).relabel Sum.inl)
      (.var (.inr i))) ((g i).relabel Sum.inl)))) (numericCross g a rest)

theorem numericCross_spec (g : Fin n → Formula K (Fin m)) (a : Fin n)
    (y : Fin m → Ω) (x : Fin n → Ω) (s : List (Fin n)) :
    Atlas.Query.holds id (numericCross g a s) (Sum.elim y x) ↔
      ∀ i ∈ s, chartExpression y (g a) * x i = chartExpression y (g i) := by
  induction s with
  | nil => simp [numericCross,Atlas.Query.holds,Test.holds,Formula.poly]
  | cons i s ih =>
    rw [numericCross,Atlas.Query.holds,ih,Atlas.Query.holds,Test.holds]
    simp only [Formula.poly,map_sub,map_mul,Formula.eval_relabel,aeval_X,Sum.elim_inr,sub_eq_zero]
    change (aeval y ((g a).poly id) * x i = aeval y ((g i).poly id) ∧ _) ↔ _
    rw [expression_aeval,expression_aeval]
    simp
end Q473Plus.Effect.Payload
