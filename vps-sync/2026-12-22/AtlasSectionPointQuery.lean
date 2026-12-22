import CommonRealize

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L]
  [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] {n c : ℕ}

def sectionPointQuery (E : List (Formula K (Fin n ⊕ Fin c)))
    (w : Formula K (Fin n ⊕ Fin c)) : Query K (Fin c) :=
  .some n (basicPatch E w)

theorem sectionPointQuery_spec [IsAlgClosed Ω] (a : Fin c → L)
    (E : List (Formula K (Fin n ⊕ Fin c))) (w : Formula K (Fin n ⊕ Fin c)) :
    Query.holds id (sectionPointQuery E w) (algebraMap L Ω ∘ a) ↔
    ∃ x : Fin n → Ω, (∀ p ∈ E.map (specializeGraphParameter a), chartExpression x p = 0) ∧
      chartExpression x (specializeGraphParameter a w) ≠ 0 := by
  rw [sectionPointQuery, Query.holds]
  exact exists_congr (fun x => basicPatch_spec a x E w)

#print axioms sectionPointQuery_spec
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
