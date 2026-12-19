import Q473.Polar.Inverse
import Q473.Polar.Index

/-! Identify the scaled intersection in the rational space with the subgroup whose
index is computed by the reduction map. Each coordinate represents a pair of copies. -/

namespace Q473.Polar

variable {X : Type*} [AddCommGroup X] [Module ℚ X]

/-- The inclusion of the short lattice into the full lattice. -/
def polarInclusion (E : AddSubgroup X) (S : Submodule ℚ X) :
    ↥(E ⊓ S.toAddSubgroup) →+ ↥E where
  toFun x := ⟨x.val, x.property.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restrict the domain of Z to the short lattice and its codomain to the full lattice. -/
def polarRestriction (Z : X →+ X) (E : AddSubgroup X) (S : Submodule ℚ X)
    (hZ : ∀ x ∈ E, Z x ∈ E) : ↥(E ⊓ S.toAddSubgroup) →+ ↥E where
  toFun x := ⟨Z x.val, hZ _ x.property.1⟩
  map_zero' := Subtype.ext (map_zero Z)
  map_add' x y := Subtype.ext (map_add Z x.val y.val)

theorem polarT_mem_intersectionLattice {p : ℕ} (hp : p ≠ 0) (a c : ℤ)
    (Z : X →+ X) (E : AddSubgroup X) (S : Submodule ℚ X) (hZ : ∀ x ∈ E, Z x ∈ E)
    (x y : ↥(E ⊓ S.toAddSubgroup)) :
    (∃ v ∈ E.prod E, polarT hp a c Z v ∈ S.toAddSubgroup.prod S.toAddSubgroup ∧
      polarUnmix a c (p • polarT hp a c Z v) = (x.val, y.val)) ↔
    (x, y) ∈ intersectionLattice p (polarInclusion E S) (polarRestriction Z E S hZ) := by
  rw [polarT_intersection hp a c Z E S hZ, mem_intersectionLattice]
  constructor
  · rintro ⟨_, w, hw, heq⟩
    exact ⟨⟨w, hw⟩, Subtype.ext heq.symm⟩
  · rintro ⟨w, hw⟩
    refine ⟨AddSubgroup.mem_prod.mpr ⟨x.property, y.property⟩, w.val, w.property, ?_⟩
    exact congrArg (fun t : ↥E => t.val) hw.symm

/-- In the ambient vector space, the scaled intersection is exactly the image of
the integral subgroup. The point u is arbitrary in the ambient space. -/
theorem polarT_intersection_image {p : ℕ} (hp : p ≠ 0) (a c : ℤ)
    (Z : X →+ X) (E : AddSubgroup X) (S : Submodule ℚ X) (hZ : ∀ x ∈ E, Z x ∈ E)
    (u : X × X) :
    (∃ v ∈ E.prod E, polarT hp a c Z v ∈ S.toAddSubgroup.prod S.toAddSubgroup ∧
      polarUnmix a c (p • polarT hp a c Z v) = u) ↔
    ∃ x y : ↥(E ⊓ S.toAddSubgroup),
      (x, y) ∈ intersectionLattice p (polarInclusion E S) (polarRestriction Z E S hZ) ∧
      (x.val, y.val) = u := by
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.mp
      ((polarT_intersection hp a c Z E S hZ u).mp h).1
    refine ⟨⟨u.1, hx⟩, ⟨u.2, hy⟩, ?_, rfl⟩
    exact (polarT_mem_intersectionLattice hp a c Z E S hZ ⟨u.1, hx⟩ ⟨u.2, hy⟩).mp h
  · rintro ⟨x, y, h, rfl⟩
    exact (polarT_mem_intersectionLattice hp a c Z E S hZ x y).mpr h

end Q473.Polar
