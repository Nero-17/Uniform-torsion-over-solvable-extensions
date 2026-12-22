import Q473Plus.Effect.ProjectiveGenerates
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem all_chart_generates {K I : Type} [Field K] [Fintype I] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] {J : Type} (e : J ≃ I) (i : J) :
    letI := (baseRing π (g ⁻¹ᵁ coordOpen (e i))).toAlgebra
    Algebra.adjoin K (Set.range fun j => g.app _ (coordRatio (e j) (e i))) = ⊤ := by
  let _ := (baseRing π (g ⁻¹ᵁ coordOpen (e i))).toAlgebra
  let R := Algebra.adjoin K (Set.range fun j => g.app _ (coordRatio (e j) (e i)))
  apply top_unique
  intro z _
  refine embedded_mem π g _ (coord_affine (e i)) R.toSubring ?_ ?_ z
  · intro b
    obtain ⟨a,rfl⟩ := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective b
    exact R.algebraMap_mem a
  · apply chart_generated (e i) (g.app _).hom R.toSubring
    intro j
    apply Algebra.subset_adjoin
    exact ⟨e.symm j,by simp only [e.apply_symm_apply]⟩

end Q473Plus.Effect.Payload
