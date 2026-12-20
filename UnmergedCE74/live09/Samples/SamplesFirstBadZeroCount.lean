import Q473SamplesFixedValid

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.firstBadZero_count (s : Stage a n) (h : s.Valid)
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
        (¬ a.family.powers.good s.V points [] ∨ Finset.univ.sup cost < k) →
        (∀ xs : List ℕ, IsLeast {i : ℕ | i ≤ n ∧
          ¬ a.family.powers.good s.V points (xs.take i)} 0) ∧
        (a.family.powers.basePart s.V).valid b ∧
        (s.actualLabels h (some none)).family.occurs k ∧ k ≤ B := by
  obtain ⟨B, cost, fibres, base, fixed⟩ := s.sharpRankFixedValid h good avoid ih
  refine ⟨B, cost, fibres, base, ?_⟩
  intro b k points valid trigger
  have bad : ¬ a.family.powers.good s.V points [] := by
    rcases trigger with failed | large
    · exact failed
    · exact ((fixed b k points valid).2 large).2.2 [] (Nat.zero_le n)
  obtain ⟨vb, occ⟩ := s.emptyPrefix_actualBase h valid points bad
  refine ⟨?_, vb, occ, base k occ⟩
  intro xs
  refine ⟨⟨Nat.zero_le n, ?_⟩, ?_⟩
  · simpa only [List.take_zero] using bad
  · intro i _
    exact Nat.zero_le i

#print axioms Stage.firstBadZero_count
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
