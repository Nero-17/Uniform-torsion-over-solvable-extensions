import SamplesTreeCheckedRoot

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine Atlas Atlas.Query

theorem Stage.repeated_tag_bound_P06 {K R α k Ω : Type}
    [Field K] [Field k] [Field Ω] [Algebra k Ω] [DecidableEq α] [Encodable α]
    {a : Ranked K} {n p r : ℕ} (s : Stage a n) (h : s.Valid)
    {one : R} {solve : Query R Empty → Bool}
    {chart : α → Query R (Fin r ⊕ Fin p)}
    (c : R → k) (ho : c one = 1)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (forest : ∀ i, SeedChartTree one solve chart (tag i))
    (indices : List (Option (Fin n))) (rep : Fin indices.length → Option (Fin n))
    (same : ∀ j, tag (indices.get j) = tag (rep j)) :
    ∀ j : Fin indices.length, ∀ m,
      (s.actualLabels h (some (indices.get j))).family.occurs m →
      m ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (tag (rep j)) (forest (rep j)).derives).val := by
  intro j m hit
  apply (forest (rep j)).checkedRoot c ho hs m
  rw [← same j]
  exact root (indices.get j) m hit

#print axioms Stage.repeated_tag_bound_P06
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
