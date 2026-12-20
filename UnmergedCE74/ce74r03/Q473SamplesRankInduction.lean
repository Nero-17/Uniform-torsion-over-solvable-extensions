import SamplesDropRank
import Q473SamplesSupCanonical
import SearchRealized

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem sampleRankInduction {K : Type} [Field K]
    (step : ∀ a : Ranked K, AtlasLocal a → a.rank = size a.family →
      (∃ B : ℕ, ∀ m, a.family.occurs m → m ≤ B) ∨
      ∃ (n : ℕ) (s : Stage a n), s.Valid ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V n) :
    ∀ G : GeometricFamily K, Good G → ∃ B : ℕ, ∀ m, G.occurs m → m ≤ B := by
  apply samplesDropRank (fun G : GeometricFamily K => ∃ B : ℕ, ∀ m, G.occurs m → m ≤ B)
  intro a ha rank
  rcases step a ha rank with done | ⟨n, s, h, avoid⟩
  · exact Or.inl done
  refine Or.inr ⟨n, s, h, ?_⟩
  intro children
  apply projection_exists_bound_canonical_children a.family n s.V avoid
  · obtain ⟨B, hb⟩ := children none
    letI := h.irrBase
    refine ⟨B, fun m hm => hb m ?_⟩
    exact a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
      (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2 m hm
  · intro i hi
    obtain ⟨M, hc⟩ := children (some ⟨i, hi⟩)
    refine ⟨M, fun m hm => hc m ?_⟩
    exact actualSmaller_occurs (s.branch h (some ⟨i, hi⟩)) (h.op i hi.le).1
      (h.op _ hi).1.isClosed_compl m hm

#print axioms sampleRankInduction
end Q473Plus.Effect.FiniteProof.Strat22
