import MarkingStableChartsNative100
import MarkingSpecOverlapNative99
namespace Q473Plus.Lie.Grid.Model
open AlgebraicGeometry CategoryTheory
variable {F E : Type} [Group F] [Field E]

noncomputable def markingTarget102 (P : MarkingCharts100 F E) : Scheme :=
  Spec (CommRingCat.of ↥(markingInvariant95 (markingAwayAction97 P.val P.property.2)))

noncomputable def markingTargetIso102 (P : MarkingCharts100 F E) :
    markingTarget102 P ≅ Spec (CommRingCat.of (Localization.Away P.val)) :=
  markingSpecIso95 (markingAwayAction97 P.val P.property.2)

noncomputable def markingTargetMap102 {P Q : MarkingCharts100 F E} (h : P.val ∣ Q.val) :
    markingTarget102 Q ⟶ markingTarget102 P :=
  Spec.map (CommRingCat.ofHom (markingInvariantRestrict99 P.property.2 Q.property.2 h))

#print axioms markingTargetIso102
end Q473Plus.Lie.Grid.Model
