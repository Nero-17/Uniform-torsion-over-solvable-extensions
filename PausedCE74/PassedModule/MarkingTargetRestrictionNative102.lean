import MarkingTargetChartNative102
namespace Q473Plus.Lie.Grid.Model
open AlgebraicGeometry CategoryTheory
variable {F E : Type} [Group F] [Field E]

variable {P Q T : MarkingCharts100 F E}

theorem marking_target_square102 (h : P.val ∣ Q.val) :
    Spec.map (CommRingCat.ofHom (markingRestrict99 h)) ≫ (markingTargetIso102 P).inv =
      (markingTargetIso102 Q).inv ≫ markingTargetMap102 (P := P) (Q := Q) h :=
  marking_spec_overlap99 P.property.2 Q.property.2 h

theorem marking_target_comp102 (h : P.val ∣ Q.val) (k : Q.val ∣ T.val) :
    markingTargetMap102 (P := Q) (Q := T) k ≫ markingTargetMap102 (P := P) (Q := Q) h =
      markingTargetMap102 (P := P) (Q := T) (h.trans k) := by
  apply (cancel_epi (markingTargetIso102 T).inv).mp
  rw [← Category.assoc,← marking_target_square102 (P := Q) (Q := T),
    Category.assoc,← marking_target_square102 (P := P) (Q := Q),
    ← marking_target_square102 (P := P) (Q := T),← Category.assoc,← Spec.map_comp]
  have eq : CommRingCat.ofHom (markingRestrict99 h) ≫ CommRingCat.ofHom (markingRestrict99 k) =
      CommRingCat.ofHom (markingRestrict99 (h.trans k)) := by
    ext x
    exact DFunLike.congr_fun (marking_restrict_comp99 h k) x
  rw [eq]

#print axioms marking_target_comp102
end Q473Plus.Lie.Grid.Model
