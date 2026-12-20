import FiberStageAllPrefixes
import AtlasPowerLocal

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem Stage.rankPointsAvoid {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M) :
    ∃ cost : Fin n → ℕ,
      (∀ i k, (s.actualLabels h (some (some i))).family.occurs k → k ≤ cost i) ∧
      ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (k : ℕ),
        Finset.univ.sup cost < k → ∀ points : Fin k ↪ a.family.points b,
        a.family.valid b →
        (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V n) →
        ∀ xs : List ℕ, xs.length ≤ n → ¬ a.family.powers.good s.V points xs := by
  classical
  have bounds : ∀ i : Fin n, ∃ M : ℕ, ∀ k,
      (s.actualLabels h (some (some i))).family.occurs k → k ≤ M :=
    fun i => ih _ (s.realizedBranch h (some i)).property (Stage.atlasPower ha s h i)
  obtain ⟨cost,hc⟩ := Classical.axiomOfChoice bounds
  refine ⟨cost,hc,?_⟩
  intro b k large points hb avoid xs len
  have small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs k := by
    intro i occ
    exact (Nat.not_le_of_lt large)
      ((hc i k occ).trans (Finset.le_sup (f := cost) (Finset.mem_univ i)))
  have bad := s.allActualPrefixesAvoid h points hb avoid small xs.reverse
    (by simpa only [List.length_reverse] using len)
  simpa only [List.reverse_reverse] using bad

#print axioms Stage.rankPointsAvoid
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
