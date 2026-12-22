import Q473Plus.Effect.ProductZeroQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {K Ω : Type} [Field Ω] {n : ℕ}

def meetingConj (one : K) (q : Fin n → Query K Empty) : Query K Empty :=
  (List.ofFn q).foldr Query.both (.atom (.zero (.sub (.coeff one) (.coeff one))))

theorem meetingConj_spec (c : K → Ω) (one : K) (q : Fin n → Query K Empty) :
    holds c (meetingConj one q) (Empty.elim : Empty → Ω) ↔
      ∀ i, holds c (q i) (Empty.elim : Empty → Ω) := by
  have aux (l : List (Query K Empty)) :
      holds c (l.foldr Query.both (.atom (.zero (.sub (.coeff one) (.coeff one)))))
        (Empty.elim : Empty → Ω) ↔ ∀ p ∈ l, holds c p (Empty.elim : Empty → Ω) := by
    induction l with
    | nil => simp [holds, Test.holds, Formula.poly]
    | cons p l ih => simp only [List.foldr_cons, holds, ih, List.forall_mem_cons]
  rw [meetingConj, aux]
  simp [List.mem_ofFn]

def pairMeetingQuery (one : K) (E : Fin n → List (Formula K (Fin n))) : Query K Empty :=
  meetingConj one fun i => meetingConj one fun j =>
    .imp (.some n (.atom (chartZeros one Sum.inl (E i))))
      (.imp (.some n (.atom (chartZeros one Sum.inl (E j))))
        (.some n (.both (.atom (chartZeros one Sum.inl (E i)))
          (.imp (.atom (.zero (.var (.inl j)))) (.atom (.zero (.coeff one)))))))

theorem pairMeetingQuery_spec (c : K → Ω) (one : K) (hc : c one = 1)
    (E : Fin n → List (Formula K (Fin n))) :
    holds c (pairMeetingQuery one E) (Empty.elim : Empty → Ω) ↔
      ∀ i j, (∃ x : Fin n → Ω, ∀ u, eval x (((E i).get u).poly c) = 0) →
        (∃ y : Fin n → Ω, ∀ u, eval y (((E j).get u).poly c) = 0) →
        ∃ x : Fin n → Ω, (∀ u, eval x (((E i).get u).poly c) = 0) ∧ x j ≠ 0 := by
  simp only [pairMeetingQuery, meetingConj_spec, holds, chartZeros_spec, Function.comp_def,
    Sum.elim_inl, Test.holds, Formula.poly, hc, map_one, one_ne_zero, aeval_X, ne_eq]

end Q473Plus.Effect.Atlas.Query

