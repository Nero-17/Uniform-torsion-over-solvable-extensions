import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Q473.GenericComponent1240

theorem lift_generic {X Y : Scheme} (f : X ⟶ Y)
    (hs : Function.Surjective f) (η : Y) (hη : IsGenericPoint η Set.univ) :
    ∃ (x : X) (C : Set X), f x = η ∧ C ∈ irreducibleComponents X ∧ x ∈ C ∧
      closure (f '' C) = Set.univ ∧ (Function.Injective f → IsGenericPoint x C) := by
  obtain ⟨x, hx⟩ := hs η
  let C : Set X := irreducibleComponent x
  have hc : C ∈ irreducibleComponents X :=
    irreducibleComponent_mem_irreducibleComponents x
  have hm : x ∈ C := mem_irreducibleComponent
  have hd : closure (f '' C) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    exact (hη.mem_closed_set_iff isClosed_closure).mp
      (subset_closure (show η ∈ f '' C from ⟨x, hm, hx⟩))
  refine ⟨x, C, hx, hc, hm, hd, ?_⟩
  intro hi
  have hg := hc.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hc)
  have hg' := hg.image f.continuous
  rw [hd] at hg'
  have he : hc.1.genericPoint = x := hi ((hg'.eq hη).trans hx.symm)
  exact he ▸ hg

end Q473.GenericComponent1240
