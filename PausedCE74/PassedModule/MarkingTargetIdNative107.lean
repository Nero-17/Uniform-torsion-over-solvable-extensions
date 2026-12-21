import MarkingTargetRestrictionNative102
namespace Q473Plus.Lie.Grid.Model
open AlgebraicGeometry CategoryTheory
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

theorem marking_target_id107 (P : MarkingCharts100 F E) :
    markingTargetMap102 (P := P) (Q := P) (dvd_refl P.val) = 𝟙 (markingTarget102 P) := by
  have hr : markingRestrict99 (dvd_refl P.val) = RingHom.id (Localization.Away P.val) := by
    apply IsLocalization.ringHom_ext (M := .powers P.val)
    apply RingHom.ext
    intro x
    exact marking_restrict_apply99 (dvd_refl P.val) x
  have hc : CommRingCat.ofHom (markingRestrict99 (dvd_refl P.val)) =
      𝟙 (CommRingCat.of (Localization.Away P.val)) := by
    rw [hr]
    rfl
  apply (cancel_epi (markingTargetIso102 P).inv).mp
  rw [← marking_target_square102 (P := P) (Q := P), hc, Spec.map_id,
    Category.id_comp, Category.comp_id]

#print axioms marking_target_id107
end Q473Plus.Lie.Grid.Model
