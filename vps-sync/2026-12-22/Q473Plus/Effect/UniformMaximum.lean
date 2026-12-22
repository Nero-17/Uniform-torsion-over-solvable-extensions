import Q473Plus.Effect.HomologyTorsion
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.Fields Q473.Variety

noncomputable def layerSize {g d : ℕ} (i : Member g d) (h : ℕ) :=
  Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h))

theorem uniform_maximum {g d h B κ : ℕ}
    (upper : ∀ i : Member g d, layerSize i h ≤ B)
    (growth : B ≤ 2^(κ*2^h))
    (lower : ∃ j : Member g d, 2^(2*g*2^h) ≤ layerSize j h) :
    ∃ i : Member g d, (∀ j : Member g d, layerSize j h ≤ layerSize i h) ∧
      2^(2*g*2^h) ≤ layerSize i h ∧ layerSize i h ≤ B ∧ B ≤ 2^(κ*2^h) := by
  classical
  obtain ⟨j,hj⟩ := lower
  let sizes := (Finset.range (B+1)).filter fun n => ∃ i : Member g d, layerSize i h = n
  have mem (i : Member g d) : layerSize i h ∈ sizes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (upper i)),i,rfl⟩
  have ne : sizes.Nonempty := ⟨_,mem j⟩
  obtain ⟨i,hi⟩ := (Finset.mem_filter.mp (sizes.max'_mem ne)).2
  have top (k : Member g d) : layerSize k h ≤ layerSize i h := by
    rw [hi]
    exact sizes.le_max' _ (mem k)
  exact ⟨i,top,hj.trans (top j),upper i,growth⟩

end Q473Plus.Effect.RankTables
