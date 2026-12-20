import CadSelectedTail
import Q473Plus.Cad.NormalInvariant

open Set Filter Topology UniformBombieriLang.BirationalTypes
namespace Q473Plus.Cad
open Q473Plus.Volume

variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
  {G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])} {D : Subgroup G}
  {k P : Type} [Field k] [CharZero k] [Field P] [Algebra k P]
  {σ : D →* (P ≃ₐ[k] P)} [CompactSpace D]

theorem PeriodComparison.cad06_normal_selected (h : PeriodComparison D σ)
    (H : Subgroup D) (hc : IsClosed (H : Set D)) (hi : H.index = 0) :
    Tendsto (fun j => (periodLevel H j).index) atTop atTop ∧
    ∃ (j : ℕ) (v : ℝ) (W : IntermediateField k P),
      0 < v ∧ W.FG ∧ W ≠ ⊥ ∧ PluricanonicalGrowth k W v ∧ GeneralType k W ∧
      (∀ g ∈ (periodReduction D j).ker, ∀ x ∈ W, σ g x = x) ∧
      ∀ m ≥ j, ∀ (J : Subgroup G), J.comap D.subtype ≤ periodLevel H m →
        ∀ B S : Subalgebra k P, NormalInvariantData σ (J.comap D.subtype) B S →
          ∀ b : P, b ∈ B → b ∈ W → b ∈ S := by
  obtain ⟨growth, j, v, pos, W, fg, ne, sec, gt, ker, fixed⟩ :=
    h.cad06_selected_tail H hc hi
  refine ⟨growth, j, v, W, pos, fg, ne, sec, gt, ker, ?_⟩
  intro m hm J sub B S data b hb hw
  exact data.mem b hb (fun g hg => fixed m hm g (sub hg) b hw)

end Q473Plus.Cad
