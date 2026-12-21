import N04
import N06

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped Classical

theorem sample_position_block_sum {I J : Type*} [Fintype I] [Fintype J]
    (block : J → Finset I) (bound : J → ℕ)
    (covered : ∀ i, ∃ j, i ∈ block j)
    (bounded : ∀ j, (block j).card ≤ bound j) :
    Fintype.card I ≤ ∑ j, bound j := by
  have sub : (Finset.univ : Finset I) ⊆ Finset.univ.biUnion block := by
    intro i _
    obtain ⟨j, hj⟩ := covered i
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
  calc
    Fintype.card I = (Finset.univ : Finset I).card := Finset.card_univ.symm
    _ ≤ (Finset.univ.biUnion block).card := Finset.card_le_card sub
    _ ≤ ∑ j, (block j).card := Finset.card_biUnion_le
    _ ≤ ∑ j, bound j := Finset.sum_le_sum fun j _ => bounded j

theorem ordered_pool_child_sum {K : Type} [Field K] {n m l : ℕ}
    (pool : Finset (Fin m)) (indices : List (Option (Fin n)))
    (child : Option (Fin n) → Payload.GeometricFamily K)
    (bound : Option (Fin n) → ℕ)
    (bounded : ∀ e d, (child e).occurs d → d ≤ bound e)
    (block : Fin indices.length → Finset (Fin l → ↥pool))
    (covered : ∀ s, ∃ j, s ∈ block j)
    (realize : ∀ j, ∃ b, (child (indices.get j)).valid b ∧
      Nonempty (↥(block j) ↪ (child (indices.get j)).points b)) :
    pool.card ^ l ≤ ∑ j : Fin indices.length, bound (indices.get j) := by
  have h := sample_position_block_sum block (fun j => bound (indices.get j)) covered
  have count : Fintype.card (Fin l → ↥pool) ≤
      ∑ j : Fin indices.length, bound (indices.get j) := by
    apply h
    intro j
    obtain ⟨b, valid, ⟨emb⟩⟩ := realize j
    apply bounded (indices.get j)
    refine ⟨b, valid, ⟨?_⟩⟩
    have card : Fintype.card ↥(block j) = (block j).card := Fintype.card_coe _
    exact (Fintype.equivFinOfCardEq card).symm.toEmbedding.trans emb
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using count

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
