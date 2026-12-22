import Q473Plus.Effect.StdHilbertEquation

namespace Q473Plus.Effect.Atlas.Query
variable {I Ω : Type}

def sparseMul (a b : List (ℚ × (I → ℕ))) : List (ℚ × (I → ℕ)) :=
  a.flatMap fun u => b.map fun v => (u.1 * v.1, u.2 + v.2)

variable [Fintype I] [Field Ω] [CharZero Ω]

noncomputable def sparseEval (x : I → Ω) (a : List (ℚ × (I → ℕ))) : Ω :=
  (a.map fun t => (t.1 : Ω) * ∏ j, x j ^ t.2 j).sum

theorem sparseEval_add (x : I → Ω) (a b : List (ℚ × (I → ℕ))) :
    sparseEval x (a ++ b) = sparseEval x a + sparseEval x b := by
  simp only [sparseEval,List.map_append,List.sum_append]

theorem sparseEval_mul (x : I → Ω) (a b : List (ℚ × (I → ℕ))) :
    sparseEval x (sparseMul a b) = sparseEval x a * sparseEval x b := by
  have row (u : ℚ × (I → ℕ)) (l : List (ℚ × (I → ℕ))) :
      sparseEval x (l.map fun v => (u.1 * v.1, u.2 + v.2)) =
        ((u.1 : Ω) * ∏ j, x j ^ u.2 j) * sparseEval x l := by
    induction l with
    | nil => simp [sparseEval]
    | cons v l ih =>
      simp only [sparseEval,List.map_cons,List.sum_cons,Pi.add_apply,pow_add,
        Finset.prod_mul_distrib,Rat.cast_mul,mul_add] at ih ⊢
      rw [ih]
      ring
  induction a with
  | nil => simp [sparseMul,sparseEval]
  | cons u a ih =>
    rw [sparseMul,List.flatMap_cons,sparseEval_add,row]
    change _ + sparseEval x (sparseMul a b) = _
    rw [ih]
    simp only [sparseEval,List.map_cons,List.sum_cons,add_mul]

end Q473Plus.Effect.Atlas.Query

