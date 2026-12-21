import Q473MarkedSchemeRestriction
import Q473Plus.Volume.Branches

open CategoryTheory AlgebraicGeometry Set TopologicalSpace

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

theorem marked_clopen_stalk_powers {X Y : Scheme} (g : X ⟶ Y)
    (e : ∀ y : Y, Y.presheaf.stalk y)
    (D : Set X) [NoetherianSpace D] (closed : IsClosed D)
    (support : ∀ x : X, x ∈ D ↔ ¬ IsUnit (g.stalkMap x (e (g x))))
    (chart : ∀ x : D, ∃ W : Set D, IsOpen W ∧ IsIrreducible W ∧ x ∈ W)
    (m : Set (irreducibleComponents D))
    (reg : ∀ x : X, Function.Injective
      (fun a : X.presheaf.stalk x => g.stalkMap x (e (g x)) * a)) :
    IsClopen (⋃ i ∈ m, i.val) ∧
    ∃ b : ∀ x : X, Ideal (X.presheaf.stalk x),
      ∀ z : D, (z ∈ ⋃ i ∈ m, i.val →
        ∀ n : ℕ, b z.val ^ n =
          (Ideal.span ({e (g z.val)} : Set (Y.presheaf.stalk (g z.val))) ^ n).map
            (g.stalkMap z.val).hom) ∧
        (z ∉ ⋃ i ∈ m, i.val → b z.val = ⊤) := by
  obtain ⟨U, V, huv, hm, _, b, hb, hv, _⟩ :=
    marked_scheme_components g e D closed support chart m reg
  refine ⟨marked_components_clopen chart m, b, ?_⟩
  intro z
  have hz := hm z.val ((support z.val).mp z.property)
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    obtain ⟨hmi, hzi⟩ := mem_iUnion.mp hi
    exact hb z.val (hz.mpr ⟨⟨i, hmi⟩, z, hzi, rfl⟩)
  · intro h
    have hcover : z.val ∈ U ⊔ V := by rw [huv]; exact Set.mem_univ _
    rcases (show z.val ∈ U ∨ z.val ∈ V from hcover) with hu | hV
    · obtain ⟨i, w, hw, he⟩ := hz.mp hu
      have hwz : w = z := Subtype.ext he
      subst w
      exact (h (mem_iUnion.mpr ⟨i.val, mem_iUnion.mpr ⟨i.property, hw⟩⟩)).elim
    · exact hv z.val hV

end Q473Plus.Volume

