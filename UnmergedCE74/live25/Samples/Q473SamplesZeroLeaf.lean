import Q473SamplesZeroStage

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry

theorem zeroLeafFibre {K : Type} [Field K] {a : Ranked K}
    (ha : AtlasLocal a) (rank : a.rank = size a.family)
    (zero : size a.family = (0,0))
    {ι : Type*} (leaves : Finset ι) (limit : ι → ℕ)
    (classify : ∀ b : Spec (CommRingCat.of K) ⟶ a.family.B, a.family.valid b →
      (∃ pieces : ι → Finset (a.family.points b),
        (∀ i ∈ leaves, (pieces i).card ≤ limit i) ∧
        ∀ x : a.family.points b, ∃ i ∈ leaves, x ∈ pieces i) ∨
      ∃ (n : ℕ) (s : Stage a n), s.Valid) :
    ∀ b : Spec (CommRingCat.of K) ⟶ a.family.B, a.family.valid b →
      Finite (a.family.points b) ∧
      Nat.card (a.family.points b) ≤ ∑ i ∈ leaves, limit i := by
  classical
  intro b hb
  rcases classify b hb with ⟨pieces, bound, cover⟩ | ⟨n, s, h⟩
  · let pool := leaves.biUnion pieces
    have mem (x : a.family.points b) : x ∈ pool :=
      Finset.mem_biUnion.mpr (cover x)
    let embed : a.family.points b ↪ ↥pool :=
      ⟨fun x => ⟨x, mem x⟩, fun _ _ e => congrArg Subtype.val e⟩
    haveI : Finite (a.family.points b) := Finite.of_injective embed embed.injective
    refine ⟨inferInstance, ?_⟩
    calc
      Nat.card (a.family.points b) ≤ Nat.card ↥pool :=
        Nat.card_le_card_of_injective embed embed.injective
      _ = pool.card := by simp [Nat.card_eq_fintype_card]
      _ ≤ ∑ i ∈ leaves, (pieces i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ leaves, limit i := Finset.sum_le_sum bound
  · exact (zeroRankNoValidStage ha rank zero s h).elim

#print axioms zeroLeafFibre
end Q473Plus.Effect.FiniteProof.Strat22
