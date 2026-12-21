import ClassPurity

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473Plus.Effect.Payload

theorem hilbert473_component_images_disjoint
    {X Y : Scheme.{0}} (g : X ⟶ Y) (inj : Function.Injective g)
    (chart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U)
    (Z W : irreducibleComponents X) (ne : Z ≠ W) :
    Disjoint (g '' Z.val) (g '' W.val) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x,hx,ex⟩ ⟨t,ht,et⟩
  have e : t = x := inj (et.trans ex.symm)
  subst t
  obtain ⟨U,ho,hu,hxu⟩ := chart x
  apply ne
  apply Subtype.ext
  exact (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho hu hxu Z hx).trans
    (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho hu hxu W ht).symm

theorem hilbert473_integral_of_open_charts
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (chart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U)
    (op : IsOpenMap g) : IsIntegral X := by
  apply hilbert_integral_of_component_images g bij chart
  intro Z
  obtain ⟨x,hx⟩ := Z.property.1.1
  obtain ⟨U,ho,hu,hxu⟩ := chart x
  refine ⟨g '' U, op U ho, ⟨g x,x,hxu,rfl⟩, Set.image_mono ?_⟩
  intro t ht
  let W : irreducibleComponents X :=
    ⟨irreducibleComponent t, irreducibleComponent_mem_irreducibleComponents t⟩
  have htw : t ∈ W.val := mem_irreducibleComponent
  have eq := (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho hu hxu Z hx).trans
    (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho hu ht W htw).symm
  rw [eq]
  exact htw

end Q473Plus.Effect.Payload
