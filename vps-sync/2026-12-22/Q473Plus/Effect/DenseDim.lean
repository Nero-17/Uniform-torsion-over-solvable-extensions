import Mathlib
namespace Q473Plus.Effect.Payload
variable {X : Type*} [TopologicalSpace X] {U : Set X} {r : ℕ}

private theorem meets_of_dim {V : Set X} (dim : r ≤ topologicalKrullDim ↥V)
    (drop : topologicalKrullDim ↥(Uᶜ : Set X) < r) : (V ∩ U).Nonempty := by
  by_contra empty
  have sub : V ⊆ Uᶜ := fun x hx hu => empty ⟨x,hx,hu⟩
  have ind : Topology.IsInducing (Set.inclusion sub) :=
    ⟨(induced_compose (f := Set.inclusion sub) (g := (Subtype.val : ↥(Uᶜ : Set X) → X))).symm⟩
  exact (not_lt_of_ge (dim.trans ind.topologicalKrullDim_le)) drop

theorem dense_of_open_dim (dim : ∀ V : Set X, IsOpen V → V.Nonempty → r ≤ topologicalKrullDim ↥V)
    (drop : topologicalKrullDim ↥(Uᶜ : Set X) < r) : Dense U :=
  dense_iff_inter_open.mpr fun V op ne => meets_of_dim (dim V op ne) drop

theorem dense_of_component_dim (op : IsOpen U)
    (dim : ∀ V ∈ irreducibleComponents X, r ≤ topologicalKrullDim ↥V)
    (drop : topologicalKrullDim ↥(Uᶜ : Set X) < r) : Dense U := by
  refine dense_iff_inter_open.mpr ?_
  rintro V hv ⟨x,hx⟩
  obtain ⟨y,_,hy⟩ := (isIrreducible_irreducibleComponent (x := x)).2 V U hv op
    ⟨x,mem_irreducibleComponent,hx⟩
    (meets_of_dim (dim _ (irreducibleComponent_mem_irreducibleComponents x)) drop)
  exact ⟨y,hy⟩
#print axioms dense_of_component_dim
end Q473Plus.Effect.Payload
