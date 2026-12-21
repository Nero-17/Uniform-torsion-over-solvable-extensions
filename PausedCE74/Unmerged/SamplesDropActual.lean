import Q473SamplesDropChild
import Q473SamplesFamilyStage

namespace Q473Plus.Effect.FiniteProof.Strat22
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 3200000

theorem sampleDropActual {K : Type} [Field K] {G : GeometricFamily K}
    (good : Good G)
    (ih : ∀ H : GeometricFamily K, Good H →
      Prod.Lex (· < ·) (· < ·) (size H) (size G) →
      ∃ M : ℕ, ∀ m, H.occurs m → m ≤ M)
    (stage : ∀ a : Ranked K, a.family = G → AtlasLocal a → a.rank = size G →
      ∃ (n : ℕ) (s : Stage a n), s.Valid ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
            z (IsLocalRing.closedPoint K) ∉ s.V n) :
    ∃ M : ℕ, ∀ m, G.occurs m → m ≤ M := by
  obtain ⟨a,e,ha,rank,children⟩ := sampleDropChild good ih
  obtain ⟨n,s,h,avoid⟩ := stage a e ha rank
  obtain ⟨M,bound⟩ := children n s h
  have actual : ∀ i : Option (Fin n), ∀ k,
      (s.actualLabels h (some i)).family.occurs k → k ≤ M :=
    fun i => bound i
  rw [← e]
  exact ⟨_, s.family_stage_bound h avoid (fun _ => M)
    (actual none) (fun i => actual (some i))⟩

end Q473Plus.Effect.FiniteProof.Strat22
