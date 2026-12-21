import SamplesRankTopBase

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem Stage.f06_rank_bound {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (B : ℕ) (base : ∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ B) :
    ∃ M : ℕ, ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (k : ℕ),
      (Fin k ↪ a.family.points b) → a.family.valid b → k ≤ M := by
  obtain ⟨cost, _, down⟩ := s.rank_top_base_descent h ha ih
  refine ⟨max (Finset.univ.sup cost) B, ?_⟩
  intro b k points hb
  rcases le_or_gt k (Finset.univ.sup cost) with small | large
  · exact small.trans (le_max_left _ _)
  exact (base k (down b k points hb large avoid).2.1).trans (le_max_right _ _)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
