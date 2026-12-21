import F06RankBound

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem Stage.f07_rank_bound_of_base_drop {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (drop : Prod.Lex (· < ·) (· < ·) (s.actualLabels h (some none)).rank a.rank)
    (localBase : AtlasLocal (s.actualLabels h (some none))) :
    ∃ M : ℕ, ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (k : ℕ),
      (Fin k ↪ a.family.points b) → a.family.valid b → k ≤ M := by
  obtain ⟨B, base⟩ := ih (s.actualLabels h (some none)) drop localBase
  exact s.f06_rank_bound h ha ih avoid B base
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
