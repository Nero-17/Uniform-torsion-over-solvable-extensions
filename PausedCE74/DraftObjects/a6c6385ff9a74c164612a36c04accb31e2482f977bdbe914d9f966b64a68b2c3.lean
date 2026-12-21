import SamplesRankPointsParent

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem rankPointsInduction {K : Type} [Field K]
    (step : ∀ a : Ranked K, AtlasLocal a →
      (∃ M : ℕ, ∀ m, a.family.occurs m → m ≤ M) ∨
      ∃ (n : ℕ) (s : Stage a n), s.Valid ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V n) :
    ∀ a : Ranked K, AtlasLocal a → ∃ M : ℕ, ∀ m, a.family.occurs m → m ≤ M := by
  have run : ∀ r d : ℕ, ∀ a : Ranked K, a.rank = (r,d) → AtlasLocal a →
      ∃ M : ℕ, ∀ m, a.family.occurs m → m ≤ M := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r outer =>
      intro d
      induction d using Nat.strong_induction_on with
      | ind d inner =>
        intro a eq ha
        rcases step a ha with done | ⟨n,s,h,avoid⟩
        · exact done
        have ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
            AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M := by
          intro c lt hc
          obtain ⟨x,y,e⟩ : ∃ x y, c.rank = (x,y) := ⟨c.rank.1,c.rank.2,rfl⟩
          rw [eq,e] at lt
          cases lt with
          | left _ _ less => exact outer _ less _ c e hc
          | right _ less => exact inner _ less c e hc
        obtain ⟨B,cost,_,_,bound⟩ := s.rankPointsParent h ha ih avoid
        exact ⟨max B (Finset.univ.sup cost), bound⟩
  intro a ha
  exact run a.rank.1 a.rank.2 a rfl ha

#print axioms rankPointsInduction
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
