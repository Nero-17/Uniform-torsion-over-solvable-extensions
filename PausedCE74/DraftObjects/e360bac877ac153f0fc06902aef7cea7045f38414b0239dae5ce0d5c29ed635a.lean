import ClassBijective
import Q473Plus.Volume.Branches

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473Plus.Effect.Payload

theorem hilbert_integral_of_component_images
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (chart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U)
    (images : ∀ Z : irreducibleComponents X,
      ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' Z.val) :
    IsIntegral X := by
  obtain ⟨x₀, _⟩ := bij.2 (genericPoint Y)
  let Z : irreducibleComponents X :=
    ⟨irreducibleComponent x₀, irreducibleComponent_mem_irreducibleComponents x₀⟩
  obtain ⟨V,hV,nV,sV⟩ := images Z
  have all : Z.val = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let W : irreducibleComponents X :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    obtain ⟨T,hT,nT,sT⟩ := images W
    have hyirr : IsIrreducible (Set.univ : Set Y) := IrreducibleSpace.isIrreducible_univ Y
    obtain ⟨y,_,hy,hyt⟩ := hyirr.2 V T hV hT
      (by simpa using nV) (by simpa using nT)
    obtain ⟨a,ha,ea⟩ := sV hy
    obtain ⟨b,hb,eb⟩ := sT hyt
    have e : b = a := bij.1 (eb.trans ea.symm)
    subst b
    obtain ⟨U,ho,hu,hau⟩ := chart a
    have eq := (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho hu hau Z ha).trans
      (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho hu hau W hb).symm
    rw [eq]
    exact mem_irreducibleComponent
  have hirr : IsIrreducible (Set.univ : Set X) := all ▸ Z.property.1
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  letI : PreirreducibleSpace X := ⟨hirr.2⟩
  letI : Nonempty X := by obtain ⟨x, _⟩ := hirr.1; exact ⟨x⟩
  exact ⟨{ toNonempty := inferInstance }, inferInstance⟩

#print axioms hilbert_integral_of_component_images
end Q473Plus.Effect.Payload


