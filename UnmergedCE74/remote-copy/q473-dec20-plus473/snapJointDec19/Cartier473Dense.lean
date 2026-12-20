import Mathlib

open AlgebraicGeometry

namespace Cartier473

theorem dense_of_no_component (X : Scheme.{0}) (D : X.Opens)
    (avoids : ∀ C ∈ irreducibleComponents X, (C ∩ (D : Set X)).Nonempty) :
    Dense (D : Set X) := by
  intro x
  rw [mem_closure_iff]
  intro V hV hx
  obtain ⟨z, _, hz⟩ := (irreducibleComponent_property x).1 V D hV D.isOpen
    ⟨x, mem_irreducibleComponent, hx⟩
    (avoids _ (irreducibleComponent_mem_irreducibleComponents x))
  exact ⟨z, hz⟩

end Cartier473
