import L06
import SamplesFiniteTree

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine Atlas Atlas.Query

theorem seed_split_family_N06 {R k Ω α K : Type} [Field k] [Field Ω]
    [Algebra k Ω] [Field K] [Encodable α] [DecidableEq α] {p r n : ℕ}
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p)) (label : List α → α)
    (tag : Option (Fin n) → α) (indices : List (Option (Fin n)))
    (forest : ∀ i, SeedChartTree one solve chart (tag i))
    (cover : ∀ (pre : List α) (a : α) (tail : List α), indices.map tag = pre ++ a :: tail →
      ∀ (x : Fin p → Ω) (v : Fin r → Ω),
        Atlas.Query.holds c (chart (label (a :: tail))) (Sum.elim v x) →
        Atlas.Query.holds c (chart a) (Sum.elim v x) ∨ Atlas.Query.holds c (chart (label tail)) (Sum.elim v x))
    (empty : ∀ (x : Fin p → Ω) (v : Fin r → Ω),
      ¬ Atlas.Query.holds c (chart (label [])) (Sum.elim v x))
    (F : Payload.GeometricFamily K)
    (root : ∀ m, F.occurs m → chartOccurs c chart Ω (label (indices.map tag)) m) :
    ∃ M : ℕ, ∀ m, F.occurs m → m ≤ M := by
  refine split_chart_family_L06 c one ho solve hs chart label (indices.map tag)
    cover ?_ empty F root
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  exact (forest i).derives

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

