import Q473Plus.Effect.ClosedProduct
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K : Type} [Fintype I] [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

theorem omitted_zero (i : I) (hi : ¬ Nonempty (g ⁻¹ᵁ coordOpen i)) (j : live g) :
    g.app (coordOpen j.val) (coordRatio i j.val) = 0 := by
  apply germ_injective_of_isIntegral X (genericPoint X) (live_point g j)
  rw [map_zero]
  by_contra hn
  have h : IsUnit (X.presheaf.germ _ (genericPoint X) (live_point g j)
      (g.app (coordOpen j.val) (coordRatio i j.val))) :=
    (isUnit_iff_ne_zero (G₀ := X.functionField)).mpr hn
  have mem := (X.mem_basicOpen _ _ (live_point g j)).mpr h
  rw [← Scheme.preimage_basicOpen,← coord_cut] at mem
  exact hi ⟨⟨_,mem.2⟩⟩

include π in
theorem projective_generates (j : live g) :
    letI := (baseRing π (projectiveOpen g j)).toAlgebra
    Algebra.adjoin K (Set.range fun i => projectiveRatio g i j) = ⊤ := by
  letI := (baseRing π (projectiveOpen g j)).toAlgebra
  let R := Algebra.adjoin K (Set.range fun i => projectiveRatio g i j)
  apply top_unique
  intro x _
  refine embedded_mem π g _ (coord_affine j.val) R.toSubring ?_ ?_ x
  · intro b
    obtain ⟨a,rfl⟩ := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective b
    exact R.algebraMap_mem a
  · apply chart_generated j.val (g.app _).hom R.toSubring
    intro i
    by_cases hi : Nonempty (g ⁻¹ᵁ coordOpen i)
    · exact Algebra.subset_adjoin (Set.mem_range_self (⟨i,hi⟩ : live g))
    · change g.app (coordOpen j.val) (coordRatio i j.val) ∈ R.toSubring
      rw [omitted_zero g i hi j]
      exact R.toSubring.zero_mem
end
end Q473Plus.Effect.Payload
