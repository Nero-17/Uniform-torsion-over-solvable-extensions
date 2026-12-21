import MarkingTargetRestrictionNative102
import MarkingProductPieceNative101
namespace Q473Plus.Lie.Grid.Model
open AlgebraicGeometry CategoryTheory
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

noncomputable def markingLeft103 (P Q : MarkingCharts100 F E) :
    markingTarget102 (markingProduct101 P Q) ⟶ markingTarget102 P :=
  markingTargetMap102 (P := P) (Q := markingProduct101 P Q) (marking_pair_divisors101 P Q).1

noncomputable def markingRight103 (P Q : MarkingCharts100 F E) :
    markingTarget102 (markingProduct101 P Q) ⟶ markingTarget102 Q :=
  markingTargetMap102 (P := Q) (Q := markingProduct101 P Q) (marking_pair_divisors101 P Q).2

theorem marking_pair_square103 (P Q : MarkingCharts100 F E) :
    (Spec.map (CommRingCat.ofHom (markingRestrict99 (marking_pair_divisors101 P Q).1)) ≫
        (markingTargetIso102 P).inv =
      (markingTargetIso102 (markingProduct101 P Q)).inv ≫ markingLeft103 P Q) ∧
    (Spec.map (CommRingCat.ofHom (markingRestrict99 (marking_pair_divisors101 P Q).2)) ≫
        (markingTargetIso102 Q).inv =
      (markingTargetIso102 (markingProduct101 P Q)).inv ≫ markingRight103 P Q) :=
  ⟨marking_target_square102 (P := P) (Q := markingProduct101 P Q) _,
    marking_target_square102 (P := Q) (Q := markingProduct101 P Q) _⟩

#print axioms marking_pair_square103
end Q473Plus.Lie.Grid.Model
