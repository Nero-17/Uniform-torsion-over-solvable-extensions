import CadSelectedTail

open Set Filter Topology UniformBombieriLang.BirationalTypes
namespace Q473Plus.Cad
open Q473Plus.Volume

variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
  {G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])} {D : Subgroup G}
  {k P : Type} [Field k] [CharZero k] [Field P] [Algebra k P]
  {σ : D →* (P ≃ₐ[k] P)} [CompactSpace D]

theorem PeriodComparison.cad06_volume_tail (h : PeriodComparison D σ)
    (H : Subgroup D) (hc : IsClosed (H : Set D)) (hi : H.index = 0) :
    ∃ (j : ℕ) (v : ℝ) (W : IntermediateField k P),
      0 < v ∧ W.FG ∧ W ≠ ⊥ ∧ GeneralType k W ∧
      PluricanonicalGrowth k W v ∧ SectionGrowth k W v ∧
      (∀ g ∈ (periodReduction D j).ker, ∀ x ∈ W, σ g x = x) ∧
      ∀ bound : ℕ, ∀ᶠ m in atTop, j ≤ m ∧ bound < (periodLevel H m).index ∧
        ∀ g ∈ periodLevel H m, ∀ x ∈ W, σ g x = x := by
  obtain ⟨growth, j, v, pos, W, fg, ne, sec, gt, ker, fixed⟩ :=
    h.cad06_selected_tail H hc hi
  refine ⟨j, v, W, pos, fg, ne, gt, sec, sec.toSections, ker, ?_⟩
  intro bound
  filter_upwards [eventually_ge_atTop j, growth.eventually (eventually_gt_atTop bound)]
    with m hm hb
  exact ⟨hm, hb, fixed m hm⟩

end Q473Plus.Cad
