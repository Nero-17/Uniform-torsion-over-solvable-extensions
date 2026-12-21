import Q473SamplesZeroLeaf

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry

theorem zeroLeafFiniteParams {K : Type} [Field K] {a : Ranked K}
    (ha : AtlasLocal a) (rank : a.rank = size a.family)
    (zero : size a.family = (0,0))
    {ι : Type*} (leaves : Finset ι) (limit : ι → ℕ)
    (classify : ∀ b : Spec (CommRingCat.of K) ⟶ a.family.B, a.family.valid b →
      (∃ (P : ι → Type*) (params : ∀ i, Finset (P i))
          (eval : ∀ i, P i → a.family.points b),
        (∀ i ∈ leaves, (params i).card ≤ limit i) ∧
        ∀ x : a.family.points b, ∃ i ∈ leaves, ∃ t ∈ params i, eval i t = x) ∨
      ∃ (n : ℕ) (s : Stage a n), s.Valid) :
    ∀ b : Spec (CommRingCat.of K) ⟶ a.family.B, a.family.valid b →
      Finite (a.family.points b) ∧
      Nat.card (a.family.points b) ≤ ∑ i ∈ leaves, limit i := by
  classical
  apply zeroLeafFibre ha rank zero leaves limit
  intro b hb
  rcases classify b hb with ⟨P, params, eval, bound, cover⟩ | stage
  · left
    refine ⟨fun i => (params i).image (eval i), ?_, ?_⟩
    · intro i hi
      exact Finset.card_image_le.trans (bound i hi)
    · intro x
      obtain ⟨i, hi, t, ht, he⟩ := cover x
      exact ⟨i, hi, Finset.mem_image.mpr ⟨t, ht, he⟩⟩
  · exact Or.inr stage

#print axioms zeroLeafFiniteParams
end Q473Plus.Effect.FiniteProof.Strat22
