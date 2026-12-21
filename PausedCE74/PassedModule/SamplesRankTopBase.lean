import SamplesRankToTop
import SamplesEmptyPrefixActualBase
import AtlasPowerLocal

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem Stage.rank_top_base_descent {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M) :
    ∃ cost : Fin n → ℕ,
      (∀ i k, (s.actualLabels h (some (some i))).family.occurs k → k ≤ cost i) ∧
      ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (k : ℕ)
        (points : Fin k ↪ a.family.points b), a.family.valid b →
        Finset.univ.sup cost < k →
        (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V n) →
        (a.family.powers.basePart s.V).valid b ∧
        (s.actualLabels h (some none)).family.occurs k ∧
        ∀ xs : List ℕ, xs.length ≤ n → ¬ a.family.powers.good s.V points xs.reverse := by
  obtain ⟨cost, bounds, extend⟩ := s.rank_extend_to_top h ha ih
  refine ⟨cost, bounds, ?_⟩
  intro b k points hb large avoid
  have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
      z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V j := by
    rintro _ rfl
    exact avoid
  have bad : ∀ xs : List ℕ, xs.length ≤ n →
      ¬ a.family.powers.good s.V points xs.reverse := by
    intro xs le good
    obtain ⟨ys, _, len, mem, hit⟩ := extend b k points hb large xs le good
    exact top _ (by simpa only [List.length_reverse] using len : (xs ++ ys).reverse.length = n)
      (a.family.powers.tuple points (xs ++ ys).reverse mem).val
      (by rw [← Category.assoc, (a.family.powers.tuple points (xs ++ ys).reverse mem).property, hb.1]) hit
  obtain ⟨valid, actual⟩ := s.emptyPrefix_actualBase h hb points (bad [] (by simp))
  exact ⟨valid, actual, bad⟩

#print axioms Stage.rank_top_base_descent
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

