import MarkingCompactStageNative118
import MarkingFixedStageNative116
import MarkingStageBasisNative117
open MeasureTheory Topology
namespace Q473Plus.Cad

theorem stage_equations118 {Δ : Type} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ]
    [CompactSpace Δ] [T2Space Δ] (tower : ℕ → Subgroup Δ) (b : ℕ)
    (H₀ : Subgroup Δ) (U₀ : ℕ → Subgroup Δ) (compactH : IsCompact (H₀ : Set Δ))
    (downU : Antitone U₀) (openU : ∀ n, IsOpen (U₀ n : Set Δ))
    (closedU : ∀ n, IsClosed (U₀ n : Set Δ))
    (sepU : ∀ x : Δ, (∀ n, x ∈ U₀ n) → x = 1)
    (memHU : ∀ n x, x ∈ tower n ↔ ∃ h ∈ H₀, h⁻¹ * x ∈ U₀ n)
    [MeasurableSpace (tower b)] (μ : Measure (tower b)) (g : tower b)
    {I R : Type*} [Zero R]
    (charts : ∀ x : tower b, ((x⁻¹ * (g * x) : tower b) : Δ) ∈ H₀ →
      ∃ (O : Set (tower b)) (f : I → (tower b) → R), IsOpen O ∧ x ∈ O ∧
        (∀ y ∈ O, ((y⁻¹ * (g * y) : tower b) : Δ) ∈ H₀ ↔ ∀ i, f i y = 0) ∧
        (∀ i, (∃ y ∈ O, f i y ≠ 0) → μ {y | y ∈ O ∧ f i y = 0} = 0))
    (exclude : ∀ (x : tower b) (U : Subgroup (tower b)), IsOpen (U : Set (tower b)) →
      (∀ u ∈ U, ((u⁻¹ * ((x⁻¹ * (g * x)) * u) : tower b) : Δ) ∈ H₀) → False) :
    μ {x : tower b | ((x⁻¹ * (g * x) : tower b) : Δ) ∈ H₀} = 0 := by
  letI : CompactSpace (tower b) := compact_stage118 tower b H₀ U₀ compactH closedU memHU
  refine fixed_stage116 tower b μ H₀ compactH.isClosed g
    (stage_basis117 tower b U₀ downU openU closedU sepU) ?_ exclude
  intro x hx
  obtain ⟨O,f,op,mem,eqn,null⟩ := charts x hx
  exact ⟨O,op,mem,fixed_equations116 μ
    {y : tower b | ((y⁻¹ * (g * y) : tower b) : Δ) ∈ H₀} O f eqn null⟩

#print axioms stage_equations118
end Q473Plus.Cad
