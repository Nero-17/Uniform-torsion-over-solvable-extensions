import Q473Plus.Cad.PeriodQuotientCharts
open Set Filter Topology NormedSpace UniformBombieriLang.BirationalTypes
namespace Q473Plus.Cad
open Q473Plus.Volume
variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
  {G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])} {D : Subgroup G}
  {k P : Type} [Field k] [CharZero k] [Field P] [Algebra k P]
  {σ : D →* (P ≃ₐ[k] P)}

theorem PeriodComparison.targets [CompactSpace D] (h : PeriodComparison D σ) :
    ∃ C : ℕ, ∃ targets : Set (IntermediateField k P), targets.Finite ∧
      (∀ W ∈ targets, W ≠ ⊥ ∧ GeneralType k W) ∧
      ∀ J : Subgroup D, IsOpen (J : Set D) → C < J.index →
        ∃ W ∈ targets, ∀ g ∈ J, ∀ x ∈ W, σ g x = x := by
  let π := periodReduction D
  have hm : Antitone fun j => (π j).ker := fun _ _ h _ hx => reduceAt_anti G h hx
  have pow : ∀ i, 0 < i → ∀ x ∈ (π i).ker, x ^ p ∈ (π (i+1)).ker := by
    intro i hi x hx
    change (x ^ p).val ∈ (reduceAt G (i+1)).ker
    rw [Subgroup.coe_pow]
    exact reduceAt_power G i hi x.val hx
  have hf : ∀ j y, IsClosed {x | π j x = y} :=
    fun j y => (reduceAt_closed G j y).preimage continuous_subtype_val
  have sep : ∀ x : D, (∀ j, π j x = 1) → x = 1 :=
    fun x hx => Subtype.ext (reduceAt_sep G x.val hx)
  cases h with
  | betti ρ he hr u br ran l hb span dense models =>
    apply level_intro hr ρ he π hm hf sep (congruence_powers p π hm pow) σ
    apply congruence_tower_targets (p := p) π hm hf sep σ
    intro H closed hi
    exact (ResolutionTower.ofCongruencePeriod _ ρ he hr H closed u br ran l hb span dense
      (models H closed hi)).toGeometric
end Q473Plus.Cad
