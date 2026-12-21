import SamplesFiniteTree

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine Atlas Atlas.Query

variable {α R : Type} [DecidableEq α] [Encodable α] {p r : ℕ}
    {one : R} {solve : Query R Empty → Bool}
    {chart : α → Query R (Fin r ⊕ Fin p)}

theorem chart_split_from_derivations {x y z : α}
    (ok : solve (splitQuery one (chart x) (chart y) (chart z)) = true)
    (left : ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (y,d))
    (right : ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (z,d)) :
    ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (x,d) := by
  apply emit_code (chartCheck one solve chart) x (.split y z) 0 ok
  intro w hw
  have choice : w = y ∨ w = z := by simpa [plans, Machine.support] using hw
  rcases choice with rfl | rfl
  · exact left
  · exact right

theorem chart_split_checked_bound {x y z : α}
    {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (c : R → k) (ho : c one = 1)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (ok : solve (splitQuery one (chart x) (chart y) (chart z)) = true)
    (left : SeedChartTree one solve chart y)
    (right : SeedChartTree one solve chart z) :
    ∃ proof : ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (x,d),
      ∀ m, chartOccurs c chart Ω x m →
        m ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) x proof).val := by
  refine ⟨chart_split_from_derivations ok left.derives right.derives, ?_⟩
  intro m occ
  exact checkedPlans (parseCode (chartCheck one solve chart)) (chartOccurs c chart Ω)
    (parse_local _ _ (chart_safe c one ho solve hs chart)) x
    (chart_split_from_derivations ok left.derives right.derives) m occ

#print axioms chart_split_from_derivations
#print axioms chart_split_checked_bound
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
