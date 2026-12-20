import TowerIndex

open Filter Topology
namespace Q473Plus.Cad

/-- CE74, lines 2786–2793. The pointed sheet identification over the
fixed stage supplies the relative degree. Only the tail needs this identification. -/
theorem common_base_sheet_volume {G : Type} [Group G] {ι : Type} [Fintype ι]
    (H : Subgroup G) (U : ℕ → Subgroup G) (anti : Antitone U) (b : ℕ)
    (finiteIndex : ∀ j, 0 < (H ⊔ U j).index)
    (Sheet : ℕ → Type) [∀ j, Fintype (Sheet j)]
    (sheets : ∀ j, b ≤ j → Sheet j ≃
      (↥(H ⊔ U b : Subgroup G) ⧸ (H ⊔ U j).comap (H ⊔ U b).subtype))
    (mass : ℕ → ι → ℕ) (weight : ι → ℝ) (volume : ℕ → ℝ)
    {cL : ℝ} (hc : 0 < cL)
    (small : ∀ v, Tendsto (fun j => (mass j v : ℝ) /
      (Fintype.card (Sheet j) : ℝ)) atTop (𝓝 0))
    (loss : ∀ᶠ j in atTop, (Fintype.card (Sheet j) : ℝ) * cL -
      (∑ v, weight v * (mass j v : ℝ)) ≤ volume j) :
    0 < cL / (2 * ((H ⊔ U b).index : ℝ)) ∧
      ∀ᶠ j in atTop, cL / (2 * ((H ⊔ U b).index : ℝ)) *
        (H ⊔ U j).index ≤ volume j := by
  have degree : ∀ᶠ j in atTop, Fintype.card (Sheet j) =
      ((H ⊔ U j).comap (H ⊔ U b).subtype).index := by
    filter_upwards [eventually_ge_atTop b] with j hj
    exact (Nat.card_eq_fintype_card (α := Sheet j)).symm.trans
      (Nat.card_congr (sheets j hj))
  apply original_tower_volume (fun j => H ⊔ U j)
    (fun _ _ h => sup_le_sup le_rfl (anti h)) b finiteIndex mass weight volume hc
  · intro v
    apply (small v).congr'
    filter_upwards [degree] with j hj
    exact congrArg (fun d : ℕ => (mass j v : ℝ) / (d : ℝ)) hj
  · filter_upwards [degree, loss] with j hj h
    rw [hj] at h
    exact h

end Q473Plus.Cad

