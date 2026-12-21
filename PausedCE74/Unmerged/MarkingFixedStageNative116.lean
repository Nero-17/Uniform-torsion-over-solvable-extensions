import MarkingFixedChartNative116
import MarkingFixedSubgroupNative116
open MeasureTheory Topology
namespace Q473Plus.Cad

theorem fixed_stage116 {Δ : Type} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ]
    (tower : ℕ → Subgroup Δ) (b : ℕ) [CompactSpace (tower b)]
    [MeasurableSpace (tower b)] (μ : Measure (tower b))
    (H₀ : Subgroup Δ) (closedH : IsClosed (H₀ : Set Δ)) (g : tower b)
    (basis : ∀ V ∈ 𝓝 (1 : tower b), ∃ U : Subgroup (tower b),
      IsOpen (U : Set (tower b)) ∧ (U : Set (tower b)) ⊆ V)
    (localEq : ∀ x : tower b, ((x⁻¹ * (g * x) : tower b) : Δ) ∈ H₀ →
      ∃ O : Set (tower b), IsOpen O ∧ x ∈ O ∧
        (O ⊆ {y : tower b | ((y⁻¹ * (g * y) : tower b) : Δ) ∈ H₀} ∨
          μ ({y : tower b | ((y⁻¹ * (g * y) : tower b) : Δ) ∈ H₀} ∩ O) = 0))
    (exclude : ∀ (x : tower b) (U : Subgroup (tower b)), IsOpen (U : Set (tower b)) →
      (∀ u ∈ U, ((u⁻¹ * ((x⁻¹ * (g * x)) * u) : tower b) : Δ) ∈ H₀) → False) :
    μ {x : tower b | ((x⁻¹ * (g * x) : tower b) : Δ) ∈ H₀} = 0 := by
  classical
  let S := {x : tower b | ((x⁻¹ * (g * x) : tower b) : Δ) ∈ H₀}
  have hc : IsCompact S := by
    have hcont : Continuous (fun x : tower b => ((x⁻¹ * (g * x) : tower b) : Δ)) :=
      continuous_subtype_val.comp (continuous_id.inv.mul (continuous_const.mul continuous_id))
    exact (closedH.preimage hcont).isCompact
  change μ S = 0
  by_contra pos
  choose O op mem dich using fun x : S => localEq x.val x.property
  obtain ⟨x,hx⟩ := fixed_chart116 μ S hc O op mem dich pos
  obtain ⟨U,hU,hu⟩ := fixed_subgroup116 (H₀.comap (tower b).subtype) g x.val
    basis (O x) (op x) (mem x) hx
  exact exclude x.val U hU hu

#print axioms fixed_stage116
end Q473Plus.Cad
