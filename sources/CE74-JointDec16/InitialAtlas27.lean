import Seed26PolyCount
namespace Q473Plus.Effect.FiniteProof
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} {J : I → Type} [∀ i, DecidableEq (J i)] (E : ∀ i, List (EquationCode (J i)))
    {K : Type} [Field K] (c : ℕ → K)
    {L : Type} [Field L] [Algebra K L] {Y : Type}

noncomputable def initialAtlasMap27 (U : I → Set Y)
    (affine : ∀ i, points {p | p ∈ (E i).map (decodeEquation c)} L ≃ ↥(U i))
    (v : Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) : Y :=
  (affine v.1 v.2).val

theorem initialAtlasCover27 (U : I → Set Y)
    (affine : ∀ i, points {p | p ∈ (E i).map (decodeEquation c)} L ≃ ↥(U i))
    (cover : (⋃ i, U i) = Set.univ) :
    Function.Surjective (initialAtlasMap27 E c (L := L) U affine) := by
  intro y
  have h : y ∈ ⋃ i, U i := by rw [cover]; exact Set.mem_univ _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  refine ⟨⟨i, (affine i).symm ⟨y, hi⟩⟩, ?_⟩
  change ((affine i) ((affine i).symm ⟨y, hi⟩)).val = y
  rw [Equiv.apply_symm_apply]

theorem initialAtlasCount27 (U : I → Set Y)
    (affine : ∀ i, points {p | p ∈ (E i).map (decodeEquation c)} L ≃ ↥(U i))
    (cover : (⋃ i, U i) = Set.univ) (bound : ℕ)
    (run : ∀ (T : Type) (chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → T),
      Function.Surjective chart → Finite T ∧ Nat.card T ≤ bound) :
    Finite Y ∧ Nat.card Y ≤ bound :=
  run Y _ (initialAtlasCover27 E c (L := L) U affine cover)

#print axioms initialAtlasCount27
end Q473Plus.Effect.FiniteProof
