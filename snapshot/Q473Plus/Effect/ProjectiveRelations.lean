import Q473Plus.Effect.StandardPatchPoints
import Q473Plus.Effect.NormalizedRelations
import Q473Plus.Effect.ProjectiveGenerates
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas
variable {K Ω I : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} [IsIntegral X] [Fintype I] {n : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] (e : Fin n ≃ I) (E : List (Formula K (Fin n)))

theorem projective_relations
    (hom : ∀ p ∈ E, ∃ d, (p.poly id).IsHomogeneous d)
    (red : (equationIdeal E).IsRadical)
    (points : ∀ y : Fin n → Ω, y ≠ 0 →
      ((∀ p ∈ E, chartExpression y p = 0) ↔ ∃ u : Spec (CommRingCat.of Ω) ⟶ X,
        u ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ∧
        hasCoordinates (u ≫ g) (y ∘ e.symm))) :
    allPatchRelations π g e (normalizedPatches E) := by
  intro i
  let V := g ⁻¹ᵁ coordOpen (e i)
  let _ := (baseRing π V).toAlgebra
  let x := fun j => g.app _ (coordRatio (e j) (e i))
  have gen : Algebra.adjoin K (Set.range x) = ⊤ := by
    let R := Algebra.adjoin K (Set.range x)
    apply top_unique
    intro z _
    refine embedded_mem π g _ (coord_affine (e i)) R.toSubring ?_ ?_ z
    · intro b
      obtain ⟨a,rfl⟩ := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective b
      exact R.algebraMap_mem a
    · apply chart_generated (e i) (g.app _).hom R.toSubring
      intro j
      apply Algebra.subset_adjoin
      exact ⟨e.symm j,by simp only [x,e.apply_symm_apply]⟩
  have : Algebra.FiniteType K Γ(X,V) := chart_finite x gen
  apply normalized_relations Ω E i hom red x
  intro y
  rw [standard_patch_points π g e i y]
  apply and_congr_right
  intro hi
  apply (points y ?_).symm
  intro hz
  rw [hz,Pi.zero_apply] at hi
  exact zero_ne_one hi

end Q473Plus.Effect.Payload
