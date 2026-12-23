import Mathlib

namespace Q473.CE74.DisjointImages

open Set

theorem unique_component_and_irreducible
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [IrreducibleSpace Y] (f : X → Y)
    (_hc : Continuous f) (hi : Function.Injective f)
    (ho : ∀ C ∈ irreducibleComponents X, ∃ U : Set Y, IsOpen U ∧ Dense U ∧ U ⊆ f '' C)
    (hd : (irreducibleComponents X).Pairwise Disjoint) :
    (irreducibleComponents X).Subsingleton ∧ IrreducibleSpace X := by
  have hu : (irreducibleComponents X).Subsingleton := by
    intro C hC D hD
    obtain ⟨U, hU, dU, sU⟩ := ho C hC
    obtain ⟨V, _, dV, sV⟩ := ho D hD
    obtain ⟨y, hyU, hyV⟩ := (dU.inter_of_isOpen_left dV hU).nonempty
    obtain ⟨a, ha, ea⟩ := sU hyU
    obtain ⟨b, hb, eb⟩ := sV hyV
    have e : a = b := hi (ea.trans eb.symm)
    subst b
    by_contra hne
    exact Set.disjoint_left.mp (hd hC hD hne) ha hb
  refine ⟨hu, (irreducibleSpace_def X).mpr ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx := irreducibleComponent_mem_irreducibleComponents x
  have he : irreducibleComponent x = (⊤ : Set X) := by
    apply top_unique
    intro y _
    rw [hu hx (irreducibleComponent_mem_irreducibleComponents y)]
    exact mem_irreducibleComponent
  rw [← he]
  exact hx.1

end Q473.CE74.DisjointImages

