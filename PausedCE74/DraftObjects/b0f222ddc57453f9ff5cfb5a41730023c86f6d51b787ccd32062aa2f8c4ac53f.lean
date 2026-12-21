import ClassBijective

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473Plus.Effect.Payload

theorem hilbert_finite_generic_closure
    {X Y : Scheme.{0}} [IsIntegral Y]
    (g : X ⟶ Y) [IsFinite g] (a : X) (ha : g a = genericPoint Y) :
    g '' closure ({a} : Set X) = Set.univ := by
  have closed : IsClosedMap g := UniversallyClosed.isClosedMap g
  have h : closure ({genericPoint Y} : Set Y) ⊆ g '' closure ({a} : Set X) := by
    apply closure_minimal _ (closed _ isClosed_closure)
    exact Set.singleton_subset_iff.mpr ⟨a, subset_closure (Set.mem_singleton a), ha⟩
  have hg : closure ({genericPoint Y} : Set Y) = Set.univ := genericPoint_spec Y
  rw [hg] at h
  exact Set.univ_subset_iff.mp h

theorem hilbert_integral_of_finite_bijective
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) [IsFinite g] (bij : Function.Bijective g) : IsIntegral X := by
  obtain ⟨a, ha⟩ := bij.2 (genericPoint Y)
  have dense : closure ({a} : Set X) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : g x ∈ g '' closure ({a} : Set X) := by
      rw [hilbert_finite_generic_closure g a ha]
      exact Set.mem_univ _
    obtain ⟨z, hz, ez⟩ := hx
    exact bij.1 ez ▸ hz
  have hirr : IsIrreducible (Set.univ : Set X) := by
    rw [← dense]
    exact isIrreducible_singleton.closure
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  letI : PreirreducibleSpace X := ⟨hirr.2⟩
  letI : Nonempty X := ⟨a⟩
  exact ⟨{ toNonempty := inferInstance }, inferInstance⟩

#print axioms hilbert_integral_of_finite_bijective
end Q473Plus.Effect.Payload
