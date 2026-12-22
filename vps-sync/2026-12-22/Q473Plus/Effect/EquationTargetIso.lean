import Q473Plus.Effect.SamePatchRange
import Q473Plus.Effect.ProjectiveChartExt
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {K : Type} [Field K] {n : ℕ} {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective (Fin n))
    [IsClosedImmersion (prod.lift π g)] (E : Fin n → List (Formula K (Fin n)))
set_option backward.isDefEq.respectTransparency false
theorem equation_target_iso (r : allPatchRelations π g (Equiv.refl _) E)
    (s : allPatchRelations (equationBase E) (equationCoordinates E) (Equiv.refl _) E) :
    ∃ a : X ≅ equationTarget E, a.hom ≫ equationBase E = π ∧ a.hom ≫ equationCoordinates E = g := by
  have cl := target_closed E
  have red := equationTarget_reduced E
  have eq := Set.Subset.antisymm
    (same_patch_range π g (equationBase E) (equationCoordinates E) E r s
      (fun y z i => projective_chart_ext y z i))
    (same_patch_range (equationBase E) (equationCoordinates E) π g E s r
      (fun y z i => projective_chart_ext y z i))
  obtain ⟨a,ha⟩ := closed_range_iso _ _ eq
  refine ⟨a,?_,?_⟩
  · simpa only [Category.assoc,prod.lift_fst] using congrArg (fun t => t ≫ prod.fst) ha
  · simpa only [Category.assoc,prod.lift_snd] using congrArg (fun t => t ≫ prod.snd) ha
end Q473Plus.Effect.Payload
