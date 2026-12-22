import Q473Plus.Effect.ProductZeroQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {K Ω I : Type} [Field Ω] {n : ℕ}

def overlapConj (one : K) (q : Fin n → Query K I) : Query K I :=
  (List.ofFn q).foldr Query.both (.atom (.zero (.sub (.coeff one) (.coeff one))))

theorem overlapConj_spec (c : K → Ω) (one : K) (q : Fin n → Query K I) (x : I → Ω) :
    holds c (overlapConj one q) x ↔ ∀ i, holds c (q i) x := by
  have aux (l : List (Query K I)) :
      holds c (l.foldr Query.both (.atom (.zero (.sub (.coeff one) (.coeff one))))) x ↔
        ∀ p ∈ l, holds c p x := by
    induction l with
    | nil => simp [holds, Test.holds, Formula.poly]
    | cons p l ih => simp only [List.foldr_cons, holds, ih, List.forall_mem_cons]
  rw [overlapConj, aux]
  simp [List.mem_ofFn]

def overlapAtlasQuery (one : K) (E : Fin n → List (Formula K (Fin n))) : Query K Empty :=
  overlapConj one fun i => .all n (.imp (.atom (chartZeros one Sum.inl (E i)))
    (.both (.atom (.zero (.sub (.var (.inl i)) (.coeff one))))
      (overlapConj one fun j =>
        .imp (.imp (.atom (.zero (.var (.inl j)))) (.atom (.zero (.coeff one))))
          (.all n (.imp
            (overlapConj one fun k : Fin n =>
              .atom (.zero (.sub (.mul (.var (.inl k)) (.var (.inr (.inl j))))
                (.var (.inr (.inl k))))))
            (.atom (chartZeros one Sum.inl (E j))))))))

theorem overlapAtlasQuery_spec (c : K → Ω) (one : K) (hc : c one = 1)
    (E : Fin n → List (Formula K (Fin n))) :
    holds c (overlapAtlasQuery one E) (Empty.elim : Empty → Ω) ↔
      ∀ i (x : Fin n → Ω), (∀ u, eval x (((E i).get u).poly c) = 0) →
        x i = 1 ∧ ∀ j, x j ≠ 0 →
          ∀ u, eval (fun k => x k / x j) (((E j).get u).poly c) = 0 := by
  simp only [overlapAtlasQuery, overlapConj_spec, holds, chartZeros_spec, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, Test.holds, Formula.poly, hc, map_one, one_ne_zero,
    aeval_X, map_sub, map_mul, sub_eq_zero, ne_eq]
  constructor
  · intro h i x hx
    exact ⟨(h i x hx).1, fun j hj =>
      (h i x hx).2 j hj (fun k => x k / x j) (fun k => div_mul_cancel₀ _ hj)⟩
  · intro h i x hx
    refine ⟨(h i x hx).1, ?_⟩
    intro j hj y hy
    have he : y = fun k => x k / x j := funext fun k => (eq_div_iff hj).mpr (hy k)
    rw [he]
    exact (h i x hx).2 j hj

end Q473Plus.Effect.Atlas.Query

