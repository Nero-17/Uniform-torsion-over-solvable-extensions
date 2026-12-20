import SamplesRankPointsParent
import PositiveSeed
import Q473Plus.Effect.SeedAvoid

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3200000

theorem seedRankParent {K : Type} [Field K] [Encodable K] [DecidableEq K]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M)
    (i : ℕ) :
    let s := seedStage a n C.D C.chart C.x i
    ∀ h : s.Valid, (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n) →
    (∀ z : Option (Fin n), Prod.Lex (· < ·) (· < ·)
      (s.actualLabels h (some z)).rank a.rank ∧ AtlasLocal (s.actualLabels h (some z))) ∧
    ∃ (B : ℕ) (cost : Fin n → ℕ),
      (∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ B) ∧
      (∀ e k, (s.actualLabels h (some (some e))).family.occurs k → k ≤ cost e) ∧
      ∀ m, a.family.occurs m → m ≤ max B (Finset.univ.sup cost) := by
  intro s h avoid
  refine ⟨?_, s.rankPointsParent h ha ih avoid⟩
  intro z
  refine ⟨(s.realizedBranch h z).property,?_⟩
  cases z with
  | none => exact Stage.atlasBase ha s h
  | some e => exact Stage.atlasPower ha s h e

#print axioms seedRankParent
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
