import SamplesRankPointsInduction

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem rankPointsTerminal {K : Type} [Field K]
    (step : ∀ a : Ranked K, AtlasLocal a →
      (∃ B : ℕ, ∀ b, a.family.valid b → Nonempty (a.family.points b ↪ Fin B)) ∨
      ∃ (n : ℕ) (s : Stage a n), s.Valid ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V n) :
    ∀ a : Ranked K, AtlasLocal a → ∃ M : ℕ, ∀ m, a.family.occurs m → m ≤ M := by
  apply rankPointsInduction
  intro a ha
  rcases step a ha with ⟨B,encode⟩ | stage
  · refine Or.inl ⟨B, ?_⟩
    rintro m ⟨b,hb,⟨points⟩⟩
    obtain ⟨code⟩ := encode b hb
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (points.trans code) (points.trans code).injective
  · exact Or.inr stage

theorem Stage.emptyRankParent {K : Type} [Field K] {a : Ranked K}
    (s : Stage a 0) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V 0) :
    ∃ B : ℕ, (∀ m, (s.actualLabels h (some none)).family.occurs m → m ≤ B) ∧
      ∀ m, a.family.occurs m → m ≤ B := by
  obtain ⟨B,cost,hb,_,parent⟩ := s.rankPointsParent h ha ih avoid
  have empty : Finset.univ.sup cost ≤ B := by
    apply Finset.sup_le
    intro i _
    exact Fin.elim0 i
  exact ⟨B,hb,fun m hm => (parent m hm).trans (max_le le_rfl empty)⟩

#print axioms rankPointsTerminal
#print axioms Stage.emptyRankParent
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
