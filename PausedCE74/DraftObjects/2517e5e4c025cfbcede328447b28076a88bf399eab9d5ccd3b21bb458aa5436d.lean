import Mathlib
open TopologicalSpace
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem componentGenericAvoid {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {C : Set X} (hc : C ∈ irreducibleComponents X)
    {x : X} (hx : IsGenericPoint x C) {U : Set X} (hu : IsOpen U) (h : x ∈ U) :
    IsOpen (U ∩ (⋃₀ (irreducibleComponents X \ {C}))ᶜ) ∧
    (C ∩ (U ∩ (⋃₀ (irreducibleComponents X \ {C}))ᶜ)).Nonempty := by
  have hf : (irreducibleComponents X \ {C}).Finite :=
    NoetherianSpace.finite_irreducibleComponents.diff
  have closed : IsClosed (⋃₀ (irreducibleComponents X \ {C})) :=
    by
      rw [Set.sUnion_eq_biUnion]
      exact isClosed_biUnion hf fun D hd => isClosed_of_mem_irreducibleComponents D hd.1
  refine ⟨hu.inter closed.isOpen_compl, x, hx.mem, h, ?_⟩
  intro hm
  obtain ⟨D, hd, hxd⟩ := Set.mem_sUnion.mp hm
  have sub : C ⊆ D :=
    (hx.mem_closed_set_iff (isClosed_of_mem_irreducibleComponents D hd.1)).mp hxd
  exact hd.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm (hc.2 hd.1.1 sub) sub))

#print axioms componentGenericAvoid
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
