import Mathlib.AlgebraicGeometry.Noetherian
import AtlasSourceGeneratedImmersion
import AtlasSourceResolvedClosure
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
theorem sourceAffineImmersion {U B : Scheme.{0}} [IsAffine U] [IsAffine B]
    [AlgebraicGeometry.IsNoetherian U] (d : U ⟶ B) [LocallyOfFiniteType d] :
    ∃ (n : ℕ) (g : U ⟶ projective (Option (Fin n))), IsImmersion (prod.lift d g) ∧
      QuasiCompact (prod.lift d g) := by
  let _ := d.appTop.hom.toAlgebra
  have ft : Algebra.FiniteType Γ(B,⊤) Γ(U,⊤) := by
    apply RingHom.finiteType_algebraMap.mp
    have h := d.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_top
    rw [show d.appLE ⊤ ⊤ le_top = d.appTop from d.appLE_eq_app] at h
    exact h
  obtain ⟨s,hs⟩ := ft.out
  let x : Fin s.card → Γ(U,⊤) :=
    Subtype.val ∘ (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hx : Algebra.adjoin Γ(B,⊤) (Set.range x) = ⊤ := by
    unfold x
    rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,Subtype.range_coe]
    exact hs
  obtain ⟨g,hg⟩ := sourceGeneratedImmersion d x hx
  refine ⟨s.card,g,hg,?_⟩
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro V hV
  exact isCompact_iff_compactSpace.mpr inferInstance
#print axioms sourceAffineImmersion
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
