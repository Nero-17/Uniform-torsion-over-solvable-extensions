import Mathlib
open Topology
namespace Q473Plus.Cad

theorem fixed_subgroup116 {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (g x : G)
    (basis : ∀ V ∈ 𝓝 (1 : G), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ V)
    (O : Set G) (op : IsOpen O) (hx : x ∈ O)
    (inside : O ⊆ {y : G | y⁻¹ * (g * y) ∈ H}) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      ∀ u ∈ U, u⁻¹ * ((x⁻¹ * (g * x)) * u) ∈ H := by
  have hv : (fun u : G => x * u) ⁻¹' O ∈ 𝓝 (1 : G) := by
    apply (op.preimage (continuous_const.mul continuous_id)).mem_nhds
    change x * 1 ∈ O
    rwa [mul_one]
  obtain ⟨U,hU,sub⟩ := basis _ hv
  refine ⟨U,hU,?_⟩
  intro u hu
  have h : (x * u)⁻¹ * (g * (x * u)) ∈ H := inside (sub hu)
  simpa only [mul_inv_rev,mul_assoc] using h

#print axioms fixed_subgroup116
end Q473Plus.Cad
