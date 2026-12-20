import Mathlib

open AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace Q473.Legendre473

theorem dim_points (X : Scheme) : topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))

theorem dim_two_opens {U V X : Scheme} (i : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (cover : ∀ x : X, x ∈ Set.range i ∨ x ∈ Set.range j)
    (hu : topologicalKrullDim U = 1) (hv : topologicalKrullDim V = 1) :
    topologicalKrullDim X = 1 := by
  refine le_antisymm ?_ (hu.symm.trans_le i.isOpenEmbedding.isInducing.topologicalKrullDim_le)
  rw [dim_points, Order.krullDim_eq_iSup_coheight]
  rw [dim_points] at hu hv
  apply iSup_le
  intro x
  rcases cover x with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · rw [coheight_eq_of_isOpenImmersion]
    exact (Order.coheight_le_krullDim u).trans_eq hu
  · rw [coheight_eq_of_isOpenImmersion]
    exact (Order.coheight_le_krullDim v).trans_eq hv

end Q473.Legendre473
