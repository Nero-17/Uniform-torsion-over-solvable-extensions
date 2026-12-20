import SamplesEmptyPrefixActualBase
import FiberStageAllPrefixes

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.sharpRankFixedValid (s : Stage a n) (h : s.Valid)
    (good : a.family.FibreAt ℂ)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      c.family.FibreAt ℂ → ∃ B : ℕ, ∀ k, c.family.occurs k → k ≤ B) :
    ∃ (B : ℕ) (cost : Fin n → ℕ),
      (∀ i m, (s.actualLabels h (some (some i))).family.occurs m → m ≤ cost i) ∧
      (∀ m, (s.actualLabels h (some none)).family.occurs m → m ≤ B) ∧
      ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (k : ℕ)
        (points : Fin k ↪ a.family.points b), a.family.valid b →
        k ≤ max B (Finset.univ.sup cost) ∧
        (Finset.univ.sup cost < k →
          (a.family.powers.basePart s.V).valid b ∧ k ≤ B ∧
          ∀ xs : List ℕ, xs.length ≤ n → ¬ a.family.powers.good s.V points xs) := by
  classical
  obtain ⟨B, hb⟩ := ih (s.actualLabels h (some none))
    (s.realizedBranch h none).property (s.branchComplex h good none)
  have costs : ∀ i : Fin n, ∃ M : ℕ, ∀ k,
      (s.actualLabels h (some (some i))).family.occurs k → k ≤ M :=
    fun i => ih _ (s.realizedBranch h (some i)).property
      (s.branchComplex h good (some i))
  obtain ⟨cost, hc⟩ := Classical.axiomOfChoice costs
  refine ⟨B, cost, hc, hb, ?_⟩
  intro b k points valid
  by_cases large : Finset.univ.sup cost < k
  · have small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs k := by
      intro i hi
      exact (Nat.not_le_of_lt large) ((hc i k hi).trans
        (Finset.le_sup (f := cost) (Finset.mem_univ i)))
    have bad := s.allActualPrefixesAvoid h points valid avoid small
    obtain ⟨vb, occ⟩ := s.emptyPrefix_actualBase h valid points (bad [] (Nat.zero_le n))
    have le := hb k occ
    refine ⟨le.trans (le_max_left _ _), fun _ => ⟨vb, le, ?_⟩⟩
    intro xs len
    simpa only [List.reverse_reverse] using
      bad xs.reverse (by simpa only [List.length_reverse] using len)
  · exact ⟨(Nat.le_of_not_gt large).trans (le_max_right _ _), fun hlt => (large hlt).elim⟩

#print axioms Stage.sharpRankFixedValid
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
