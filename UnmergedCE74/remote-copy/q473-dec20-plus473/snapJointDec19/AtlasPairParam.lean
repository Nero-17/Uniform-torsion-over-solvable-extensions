import CommonSpecialize
import Q473Plus.Effect.PairMeetingQuery
import Q473Plus.Effect.OverlapAtlasQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L]
  [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] {b c : ℕ}

def pairMeetingParam (H : Fin b → List (Formula K (Fin b ⊕ Fin c))) :
    Query K (Fin c) :=
  overlapConj 1 fun i => overlapConj 1 fun j =>
    .imp (.some b (vanishes (H i)))
      (.imp (.some b (vanishes (H j)))
        (.some b (.both (vanishes (H i)) (.atom (.neg (.zero (.var (.inl j))))))))

theorem pairMeetingParam_spec (H : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (y : Fin c → L) :
    holds id (pairMeetingParam H) (algebraMap L Ω ∘ y) ↔
      holds (algebraMap L Ω) (pairMeetingQuery 1 (fun i => (H i).map (specializeGraphParameter y)))
        (Empty.elim : Empty → Ω) := by
  have eq (x : Fin b → Ω) (p : Formula L (Fin b)) :
      chartExpression x p = eval x (p.poly (algebraMap L Ω)) := by
    induction p <;> simp_all [chartExpression, Formula.poly]
  have zeros (x : Fin b → Ω) (ps : List (Formula L (Fin b))) :
      (∀ p ∈ ps, chartExpression x p = 0) ↔
        ∀ u, eval x ((ps.get u).poly (algebraMap L Ω)) = 0 := by
    constructor
    · intro h u
      rw [← eq]
      exact h _ (List.get_mem _ _)
    · intro h p hp
      obtain ⟨u, rfl⟩ := List.mem_iff_get.mp hp
      rw [eq]
      exact h u
  rw [pairMeetingQuery_spec _ _ (map_one _)]
  have conj (q : Fin b → Query K (Fin c)) :
      holds id (overlapConj 1 q) (algebraMap L Ω ∘ y) ↔
        ∀ i, holds id (q i) (algebraMap L Ω ∘ y) := by
    have aux (l : List (Query K (Fin c))) :
        holds id (l.foldr Query.both (.atom (.zero (.sub (.coeff 1) (.coeff 1)))))
          (algebraMap L Ω ∘ y) ↔ ∀ p ∈ l, holds id p (algebraMap L Ω ∘ y) := by
      induction l with
      | nil => simp [holds, Test.holds, Formula.poly]
      | cons p l ih => simp only [List.foldr_cons, holds, ih, List.forall_mem_cons]
    simp [overlapConj, aux, List.mem_ofFn]
  simp only [pairMeetingParam, conj, holds, vanishes_spec, zeros,
    Test.holds, Formula.poly, aeval_X, Sum.elim_inl, ne_eq]

#print axioms pairMeetingParam_spec
end Q473Plus.Effect.Atlas.Query
