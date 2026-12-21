import Q473SamplesZeroRank
import AtlasPowerChildren

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry

theorem zeroRankNoValidStage {K : Type} [Field K] {a : Ranked K}
    (ha : AtlasLocal a) (rank : a.rank = size a.family)
    (zero : size a.family = (0,0)) {n : ℕ} (s : Stage a n) : ¬ s.Valid := by
  intro h
  exact zeroRankNoChild zero rank (s.realizedBranch h none) (Stage.atlasBase ha s h)

theorem zeroRankTerminalPoints {K : Type} [Field K] {a : Ranked K}
    (ha : AtlasLocal a) (rank : a.rank = size a.family)
    (zero : size a.family = (0,0))
    (casesAtRoot : (∃ M : ℕ, ∀ m, a.family.occurs m → m ≤ M) ∨
      ∃ (n : ℕ) (s : Stage a n), s.Valid) :
    ∃ M : ℕ, ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B), a.family.valid b →
      Finite (a.family.points b) ∧ Nat.card (a.family.points b) ≤ M := by
  classical
  rcases casesAtRoot with ⟨M, bound⟩ | ⟨n, s, h⟩
  · refine ⟨M, ?_⟩
    intro b hb
    have bd (t : Finset (a.family.points b)) : t.card ≤ M :=
      bound _ (a.family.sample hb t Subtype.val Subtype.val_injective)
    have fin : Finite (a.family.points b) := by
      by_contra hf
      let : Infinite (a.family.points b) := ⟨hf⟩
      obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq (a.family.points b) (M + 1)
      have hcard := bd t
      rw [ht] at hcard
      exact Nat.not_succ_le_self M hcard
    letI := Fintype.ofFinite (a.family.points b)
    exact ⟨fin, by simpa [Nat.card_eq_fintype_card] using bd Finset.univ⟩
  · exact (zeroRankNoValidStage ha rank zero s h).elim

#print axioms zeroRankNoValidStage
#print axioms zeroRankTerminalPoints
end Q473Plus.Effect.FiniteProof.Strat22

