import ClassDominant

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert_integral_of_pure_branch_dimension
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (pureDim : ∀ Z W : irreducibleComponents X,
      topologicalKrullDim Z.val = topologicalKrullDim W.val)
    (generic : ∀ Z : irreducibleComponents X, ∃ z : X, IsGenericPoint z Z.val)
    (preserve : ∀ Z : irreducibleComponents X, ∀ z : X, IsGenericPoint z Z.val →
      topologicalKrullDim Z.val = topologicalKrullDim (closure ({g z} : Set Y)))
    (dropDim : ∀ y : Y, y ≠ genericPoint Y →
      topologicalKrullDim (closure ({y} : Set Y)) <
        topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    IsIntegral X := by
  obtain ⟨a, ha⟩ := bij.2 (genericPoint Y)
  let W : irreducibleComponents X :=
    ⟨irreducibleComponent a, irreducibleComponent_mem_irreducibleComponents a⟩
  obtain ⟨w, hw⟩ := generic W
  have hit : g w = genericPoint Y := by
    have aw : a ∈ closure ({w} : Set X) := by
      change closure ({w} : Set X) = W.val at hw
      rw [hw]
      exact mem_irreducibleComponent
    have sub : closure ({w} : Set X) ⊆ g ⁻¹' closure ({g w} : Set Y) := by
      apply closure_minimal _ (isClosed_closure.preimage g.continuous)
      exact Set.singleton_subset_iff.mpr (subset_closure (Set.mem_singleton _))
    have hy : g a ∈ closure ({g w} : Set Y) := sub aw
    rw [ha] at hy
    have eq : closure ({genericPoint Y} : Set Y) = closure ({g w} : Set Y) := by
      apply Set.Subset.antisymm
      · exact closure_minimal (Set.singleton_subset_iff.mpr hy) isClosed_closure
      · rw [show closure ({genericPoint Y} : Set Y) = Set.univ from genericPoint_spec Y]
        exact Set.subset_univ _
    by_contra hn
    have bad := dropDim (g w) hn
    rw [eq] at bad
    exact lt_irrefl _ bad
  apply hilbert_integral_of_generic_images g bij
  intro Z
  obtain ⟨z, hz⟩ := generic Z
  refine ⟨z, hz, ?_⟩
  by_contra hn
  have bad := dropDim (g z) hn
  have same := (preserve Z z hz).symm.trans ((pureDim Z W).trans (preserve W w hw))
  rw [hit] at same
  exact (ne_of_lt bad) same

end Q473Plus.Effect.Payload
