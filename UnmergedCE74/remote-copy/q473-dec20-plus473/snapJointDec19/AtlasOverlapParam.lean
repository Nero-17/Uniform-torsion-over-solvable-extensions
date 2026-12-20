import CommonSpecialize
import Q473Plus.Effect.OverlapAtlasQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L]
  [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] {b c : ℕ}

theorem overlapConj_base {I : Type} (q : Fin b → Query K I) (x : I → Ω) :
    holds id (overlapConj 1 q) x ↔ ∀ i, holds id (q i) x := by
  have aux (l : List (Query K I)) :
      holds id (l.foldr Query.both (.atom (.zero (.sub (.coeff 1) (.coeff 1))))) x ↔
        ∀ p ∈ l, holds id p x := by
    induction l with
    | nil => simp [holds, Test.holds, Formula.poly]
    | cons p l ih => simp only [List.foldr_cons, holds, ih, List.forall_mem_cons]
  rw [overlapConj, aux]
  simp [List.mem_ofFn]

def overlapParam (H : Fin b → List (Formula K (Fin b ⊕ Fin c))) : Query K (Fin c) :=
  overlapConj 1 fun i => .all b (.imp (vanishes (H i))
    (.both (.atom (.zero (.sub (.var (.inl i)) (.coeff 1))))
      (overlapConj 1 fun j =>
        .imp (.imp (.atom (.zero (.var (.inl j)))) (.atom (.zero (.coeff 1))))
          (.all b (.imp
            (overlapConj 1 fun k : Fin b =>
              .atom (.zero (.sub (.mul (.var (.inl k)) (.var (.inr (.inl j))))
                (.var (.inr (.inl k))))))
            ((vanishes (H j)).rename (Sum.map id Sum.inr)))))))

theorem overlapParam_spec (H : Fin b → List (Formula K (Fin b ⊕ Fin c))) (y : Fin c → L) :
    holds id (overlapParam H) (algebraMap L Ω ∘ y) ↔
      holds (algebraMap L Ω) (overlapAtlasQuery 1
        (fun i => (H i).map (specializeGraphParameter y))) (Empty.elim : Empty → Ω) := by
  rw [overlapAtlasQuery_spec _ _ (map_one _)]
  have skip (z x : Fin b → Ω) :
      Sum.elim z (Sum.elim x (algebraMap L Ω ∘ y)) ∘ Sum.map id Sum.inr =
        Sum.elim z (algebraMap L Ω ∘ y) := by
    funext k
    cases k <;> rfl
  have ev (x : Fin b → Ω) (p : Formula L (Fin b)) :
      chartExpression x p = eval x (p.poly (algebraMap L Ω)) := by
    induction p <;> simp_all only [chartExpression, Formula.poly, eval_C, eval_X,
      map_add, map_mul, map_sub]
  have test (i : Fin b) (x : Fin b → Ω) :
      holds id (vanishes (H i)) (Sum.elim x (algebraMap L Ω ∘ y)) ↔
        ∀ u, eval x ((((H i).map (specializeGraphParameter y)).get u).poly
          (algebraMap L Ω)) = 0 := by
    rw [vanishes_spec]
    constructor
    · intro h u
      rw [← ev]
      exact h _ (List.get_mem _ _)
    · intro h p hp
      obtain ⟨u, rfl⟩ := List.mem_iff_get.mp hp
      rw [ev]
      exact h u
  simp only [overlapParam, overlapConj_base, holds, holds_rename, skip, test,
    Sum.elim_inl, Sum.elim_inr, Test.holds, Formula.poly, id_eq, map_one, one_ne_zero,
    aeval_X, map_sub, map_mul, sub_eq_zero, ne_eq]
  constructor
  · intro h i x hx
    exact ⟨(h i x hx).1, fun j hj =>
      (h i x hx).2 j hj (fun k => x k / x j) (fun k => div_mul_cancel₀ _ hj)⟩
  · intro h i x hx
    refine ⟨(h i x hx).1, ?_⟩
    intro j hj z hz
    have he : z = fun k => x k / x j := funext fun k => (eq_div_iff hj).mpr (hz k)
    rw [he]
    exact (h i x hx).2 j hj

#print axioms overlapParam_spec
end Q473Plus.Effect.Atlas.Query
