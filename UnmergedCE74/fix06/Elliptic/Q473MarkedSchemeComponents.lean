import Q473MarkedSchemeRestriction
import Q473Plus.Volume.Branches

open AlgebraicGeometry Set TopologicalSpace

namespace Q473Plus.Volume

theorem marked_scheme_components {X Y : Scheme} (g : X ⟶ Y)
    (e : ∀ y : Y, Y.presheaf.stalk y)
    (D : Set X) [NoetherianSpace D] (closed : IsClosed D)
    (support : ∀ x : X, x ∈ D ↔ ¬ IsUnit (g.stalkMap x (e (g x))))
    (chart : ∀ x : D, ∃ W : Set D, IsOpen W ∧ IsIrreducible W ∧ x ∈ W)
    (m : Set (irreducibleComponents D))
    (reg : ∀ x : X, Function.Injective
      (fun a : X.presheaf.stalk x => g.stalkMap x (e (g x)) * a)) :
    ∃ U V : X.Opens, U ⊔ V = ⊤ ∧
      (∀ x : X, ¬ IsUnit (g.stalkMap x (e (g x))) →
        (x ∈ U ↔ ∃ i : m, x ∈ (Subtype.val : D → X) '' i.val.val)) ∧
      (∀ x : X, x ∈ U → x ∈ V → IsUnit (g.stalkMap x (e (g x)))) ∧
      ∃ b : ∀ x : X, Ideal (X.presheaf.stalk x),
        (∀ x : X, x ∈ U → ∀ n : ℕ,
          b x ^ n = (Ideal.span ({e (g x)} : Set (Y.presheaf.stalk (g x))) ^ n).map
            (g.stalkMap x).hom) ∧
        (∀ x : X, x ∈ V → b x = ⊤) ∧
        (∀ x : X, ∃ a : X.presheaf.stalk x, b x = Ideal.span {a} ∧
          Function.Injective (fun z => a * z)) := by
  letI : Finite (irreducibleComponents D) :=
    (NoetherianSpace.finite_irreducibleComponents (α := D)).to_subtype
  refine marked_scheme_restriction g e
    (fun i : irreducibleComponents D => (Subtype.val : D → X) '' i.val) m ?_ ?_ ?_ reg
  · intro i
    exact closed.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents _ i.property)
  · intro x hx
    let z : D := ⟨x, (support x).mpr hx⟩
    exact ⟨⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩,
      z, mem_irreducibleComponent, rfl⟩
  · intro i j hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hi, rfl⟩ ⟨y, hj, he⟩
    have hxy : y = x := Subtype.ext he
    subst y
    obtain ⟨W, ho, hw, hx⟩ := chart x
    exact hne (Subtype.ext ((component_eq_of_irreducible_neighbourhood ho hw hx i hi).trans
      (component_eq_of_irreducible_neighbourhood ho hw hx j hj).symm))

end Q473Plus.Volume
