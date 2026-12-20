import SearchChartEnd

namespace Q473Plus.Effect.FiniteProof

def affineDegreeMaximum {D : ℕ} {ι : Type} [Fintype ι]
    (b : Fin D → ι → ℕ) : ℕ :=
  Finset.univ.sup fun e => ∑ i, b e i

theorem affineDegreeMaximum_leaves {D : ℕ} {ι X : Type} [Fintype ι]
    (b : Fin D → ι → ℕ) (e : Fin D) (U : ι → Finset X)
    (localBound : ∀ i, (U i).card ≤ b e i)
    (s : Finset X) (cover : ∀ x ∈ s, ∃ i, x ∈ U i) :
    s.card ≤ affineDegreeMaximum b := by
  classical
  have sub : s ⊆ Finset.univ.biUnion U := by
    intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩
  calc
    s.card ≤ (Finset.univ.biUnion U).card := Finset.card_le_card sub
    _ ≤ ∑ i, (U i).card := Finset.card_biUnion_le
    _ ≤ ∑ i, b e i := Finset.sum_le_sum fun i _ => localBound i
    _ ≤ affineDegreeMaximum b :=
      Finset.le_sup (f := fun j => ∑ i, b j i) (Finset.mem_univ e)

end Q473Plus.Effect.FiniteProof
