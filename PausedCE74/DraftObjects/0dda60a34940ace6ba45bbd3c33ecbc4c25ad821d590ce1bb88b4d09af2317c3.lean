import Q473SamplesDropChild
import Q473SamplesSupCanonical
import SearchRealized

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 2400000

theorem sampleSupRank {K : Type} [Field K] {G : GeometricFamily K}
    (good : Good G)
    (ih : ∀ H : GeometricFamily K, Good H →
      Prod.Lex (· < ·) (· < ·) (size H) (size G) →
      ∃ M : ℕ, ∀ m, H.occurs m → m ≤ M) :
    ∃ a : Ranked K, a.family = G ∧ AtlasLocal a ∧ a.rank = size G ∧
      ∀ (n : ℕ) (s : Stage a n), s.Valid →
      (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n) →
      ∃ N : ℕ, ∀ m, G.occurs m → m ≤ N := by
  obtain ⟨a, e, ha, rank, children⟩ := sampleDropChild good ih
  refine ⟨a, e, ha, rank, ?_⟩
  intro n s h avoid
  obtain ⟨M, bound⟩ := children n s h
  rw [← e]
  apply projection_exists_bound_canonical_children a.family n s.V avoid
  · refine ⟨M, ?_⟩
    letI := h.irrBase
    intro m hm
    apply bound none m
    exact a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
      (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2 m hm
  · intro i hi
    refine ⟨M, ?_⟩
    intro m hm
    apply bound (some ⟨i, hi⟩) m
    exact actualSmaller_occurs (s.branch h (some ⟨i, hi⟩)) (h.op i hi.le).1
      (h.op _ hi).1.isClosed_compl m hm

#print axioms sampleSupRank
end Q473Plus.Effect.FiniteProof.Strat22
