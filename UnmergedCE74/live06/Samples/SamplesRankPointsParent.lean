import SamplesRankPoints
import SamplesEmptyPrefixActualBase
import AtlasPowerBase

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem Stage.rankPointsParent {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n) :
    ∃ (B : ℕ) (cost : Fin n → ℕ),
      (∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ B) ∧
      (∀ i k, (s.actualLabels h (some (some i))).family.occurs k → k ≤ cost i) ∧
      ∀ m, a.family.occurs m → m ≤ max B (Finset.univ.sup cost) := by
  obtain ⟨cost, hc, prefixes⟩ := s.rankPointsAvoid h ha ih
  obtain ⟨B, hb⟩ := ih (s.realizedBranch h none).val
    (s.realizedBranch h none).property (Stage.atlasBase ha s h)
  refine ⟨B, cost, hb, hc, ?_⟩
  intro m hm
  rcases le_or_gt m (Finset.univ.sup cost) with small | large
  · exact small.trans (le_max_right _ _)
  obtain ⟨b, valid, ⟨points⟩⟩ := hm
  have bad := prefixes b m large points valid avoid [] (Nat.zero_le n)
  have base := (s.emptyPrefix_actualBase h valid points bad).2
  exact (hb m base).trans (le_max_left _ _)

#print axioms Stage.rankPointsParent
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
