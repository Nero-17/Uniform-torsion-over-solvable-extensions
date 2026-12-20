import ClassBijective

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473Plus.Effect.Payload

theorem hilbert_integral_of_generic_images
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (dominates : ∀ Z : irreducibleComponents X,
      ∃ z : X, IsGenericPoint z Z.val ∧ g z = genericPoint Y) :
    IsIntegral X := by
  obtain ⟨a,ha⟩ := bij.2 (genericPoint Y)
  have dense : closure ({a} : Set X) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨b,hb,eb⟩ := dominates
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    have eq : a = b := bij.1 (ha.trans eb.symm)
    change closure ({b} : Set X) = irreducibleComponent x at hb
    rw [eq, hb]
    exact mem_irreducibleComponent
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  have hirr : IsIrreducible (Set.univ : Set X) := by
    rw [← dense]
    exact isIrreducible_singleton.closure
  letI : PreirreducibleSpace X := ⟨hirr.2⟩
  letI : Nonempty X := by obtain ⟨x, _⟩ := hirr.1; exact ⟨x⟩
  exact ⟨{ toNonempty := inferInstance }, inferInstance⟩

#print axioms hilbert_integral_of_generic_images
end Q473Plus.Effect.Payload


