import SearchChart
namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query

theorem samplesChartCoverPower66 {R k Ω α I : Type} [Field k] [Field Ω] [Algebra k Ω]
    {p r m : ℕ} (c : R → k) (chart : α → Query R (Fin r ⊕ Fin p))
    (s : Finset I) (tag : I → α) (pool : I → Finset (Fin m))
    (cover : ∀ j : Fin m, ∃ i ∈ s, j ∈ pool i)
    (coordinates : ∀ i ∈ s, (pool i).Nonempty →
      ∃ (x : Fin p → Ω) (v : ↥(pool i) ↪ (Fin r → Ω)),
        ∀ j, Atlas.Query.holds c (chart (tag i)) (Sum.elim (v j) x))
    (M : I → ℕ)
    (bound : ∀ i ∈ s, ∀ t, chartOccurs c chart Ω (tag i) t → t ≤ M i)
    (l : ℕ) : Fintype.card (Fin l → Fin m) ≤ (∑ i ∈ s, M i) ^ l := by
  classical
  have localBound : ∀ i ∈ s, (pool i).card ≤ M i := by
    intro i hi
    by_cases h : (pool i).Nonempty
    · obtain ⟨x,v,hv⟩ := coordinates i hi h
      let order : Fin (pool i).card ≃ ↥(pool i) :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe (pool i))).symm
      exact bound i hi _ ⟨x, v ∘ order, v.injective.comp order.injective, fun j => hv (order j)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _
  have sub : (Finset.univ : Finset (Fin m)) ⊆ s.biUnion pool := by
    intro j _
    exact Finset.mem_biUnion.mpr (cover j)
  have hsum : (s.biUnion pool).card ≤ ∑ i ∈ s, (pool i).card := by
    apply Finset.card_biUnion_le
  have hm : m ≤ ∑ i ∈ s, M i := by
    simpa using (Finset.card_le_card sub).trans (hsum.trans (Finset.sum_le_sum localBound))
  simpa only [Fintype.card_fun, Fintype.card_fin] using Nat.pow_le_pow_left hm l

#print axioms samplesChartCoverPower66
end Q473Plus.Effect.FiniteProof
