import Q473Plus.Cad.PeriodTargets

open Set Filter Topology UniformBombieriLang.BirationalTypes
namespace Q473Plus.Cad
open Q473Plus.Volume

variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
  {G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])} {D : Subgroup G}
  {k P : Type} [Field k] [CharZero k] [Field P] [Algebra k P]
  {σ : D →* (P ≃ₐ[k] P)} [CompactSpace D]

theorem PeriodComparison.cad06_geometric (h : PeriodComparison D σ)
    (H : Subgroup D) (closed : IsClosed (H : Set D)) (hi : H.index = 0) :
    GeometricTower p (periodLevel H) (fun j vol =>
      ∃ W : IntermediateField k P, W.FG ∧ W ≠ ⊥ ∧
        PluricanonicalGrowth k W vol ∧
        (∀ g ∈ H, ∀ x ∈ W, σ g x = x) ∧
        (∀ g ∈ (periodReduction D j).ker, ∀ x ∈ W, σ g x = x)) := by
  cases h with
  | betti ρ he hr u br ran l hb span dense models =>
    exact (ResolutionTower.ofCongruencePeriod _ ρ he hr H closed u br ran l hb span dense
      (models H closed hi)).toGeometric

theorem PeriodComparison.cad06_common_target (h : PeriodComparison D σ)
    (T : ℕ → Subgroup D) (op : ∀ j, IsOpen (T j : Set D)) (anti : Antitone T)
    (growth : Tendsto (fun j => (T j).index) atTop atTop) :
    ∃ W : IntermediateField k P, W ≠ ⊥ ∧ GeneralType k W ∧
      ∀ᶠ j in atTop, ∀ g ∈ T j, ∀ x ∈ W, σ g x = x := by
  obtain ⟨C, targets, _, valid, cover⟩ := h.targets
  obtain ⟨j, hj⟩ := (growth.eventually (eventually_gt_atTop C)).exists
  obtain ⟨W, hw, fixed⟩ := cover (T j) (op j) hj
  exact ⟨W, (valid W hw).1, (valid W hw).2,
    (eventually_ge_atTop j).mono fun _ hn g hg => fixed g (anti hn hg)⟩

end Q473Plus.Cad
