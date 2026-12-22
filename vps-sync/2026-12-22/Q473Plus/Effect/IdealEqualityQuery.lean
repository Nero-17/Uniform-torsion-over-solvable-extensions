import Q473Plus.Effect.HermannBound
import Q473Plus.Effect.LiftUnit
namespace Q473Plus.Effect.Atlas.Query
variable {R Ω : Type} [Field Ω] {n m l : ℕ}

def idealIncluded (one : R) (g : Fin m → Formula R (Fin n)) (h : Fin l → Formula R (Fin n)) :=
  eachQuery one fun i => idealMember one h (g i)

def idealEqual (one : R) (g : Fin m → Formula R (Fin n)) (h : Fin l → Formula R (Fin n)) :=
  Query.both (idealIncluded one g h) (idealIncluded one h g)

theorem idealIncluded_spec [Infinite Ω] (ref : HermannBound Ω) (c : R → Ω) (one : R)
    (hc : c one = 1) (g : Fin m → Formula R (Fin n)) (h : Fin l → Formula R (Fin n)) :
    holds c (idealIncluded one g h) (Empty.elim : Empty → Ω) ↔
      Ideal.span (Set.range fun i => (g i).poly c) ≤ Ideal.span (Set.range fun i => (h i).poly c) := by
  rw [idealIncluded,eachQuery_spec,Ideal.span_le]
  simp only [idealMember_spec ref c one hc,Set.range_subset_iff]
  rfl

theorem idealEqual_spec [Infinite Ω] (ref : HermannBound Ω) (c : R → Ω) (one : R)
    (hc : c one = 1) (g : Fin m → Formula R (Fin n)) (h : Fin l → Formula R (Fin n)) :
    holds c (idealEqual one g h) (Empty.elim : Empty → Ω) ↔
      Ideal.span (Set.range fun i => (g i).poly c) = Ideal.span (Set.range fun i => (h i).poly c) := by
  rw [idealEqual,holds,idealIncluded_spec ref c one hc,idealIncluded_spec ref c one hc,
    le_antisymm_iff]
end Q473Plus.Effect.Atlas.Query
