import SamplesRankPoints
import AtlasPowerLocal

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem Stage.rank_extension_exists {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M) :
    ∃ cost : Fin n → ℕ,
      (∀ i k, (s.actualLabels h (some (some i))).family.occurs k → k ≤ cost i) ∧
      ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (k : ℕ)
        (points : Fin k ↪ a.family.points b), a.family.valid b →
        ∀ (xs : List ℕ) (hi : xs.length < n),
        a.family.powers.good s.V points xs.reverse →
        cost ⟨xs.length, hi⟩ < k →
        ∃ x ∈ Finset.range k, a.family.powers.good s.V points (xs ++ [x]).reverse := by
  classical
  obtain ⟨cost, bounds, _⟩ := s.rankPointsAvoid h ha ih
  refine ⟨cost, bounds, ?_⟩
  intro b k points hb xs hi good large
  by_contra noneGood
  have bad := s.appendBadActual h points hb xs hi good
  have full : (Finset.range k).filter (fun x =>
      ¬ a.family.powers.good s.V points (xs ++ [x]).reverse) = Finset.range k := by
    apply Finset.filter_true_of_mem
    intro x hx hg
    exact noneGood ⟨x, hx, hg⟩
  rw [full, Finset.card_range] at bad
  exact (Nat.not_le_of_lt large) (bounds ⟨xs.length, hi⟩ k bad)

#print axioms Stage.rank_extension_exists
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
