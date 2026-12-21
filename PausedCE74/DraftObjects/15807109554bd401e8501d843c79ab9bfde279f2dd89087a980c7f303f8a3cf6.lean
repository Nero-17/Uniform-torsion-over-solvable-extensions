import ClassPurity

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert_integral_of_local_images
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (charts : ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U ∧
      ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' U) :
    IsIntegral X := by
  apply hilbert_integral_of_component_images g bij
  · intro x
    obtain ⟨U,o,i,h,_⟩ := charts x
    exact ⟨U,o,i,h⟩
  · intro Z
    obtain ⟨x,hx⟩ := Z.property.1.1
    obtain ⟨U,o,i,h,V,v,n,s⟩ := charts x
    refine ⟨V,v,n,s.trans (Set.image_mono ?_)⟩
    intro a ha
    let W : irreducibleComponents X :=
      ⟨irreducibleComponent a, irreducibleComponent_mem_irreducibleComponents a⟩
    have e := (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood o i h Z hx).trans
      (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood o i ha W
        mem_irreducibleComponent).symm
    rw [e]
    exact mem_irreducibleComponent

end Q473Plus.Effect.Payload
