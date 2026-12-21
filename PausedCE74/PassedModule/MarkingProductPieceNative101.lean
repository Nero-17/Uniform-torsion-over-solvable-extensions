import MarkingOpenCoverNative100
import MarkingRestrictNative99
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

noncomputable def markingProduct101 (P Q : MarkingCharts100 F E) :
    MarkingCharts100 F E :=
  ⟨P.val * Q.val, fun q hq => P.property.1 q ((marking_intersection99 q).mp hq).1,
    fun u => by rw [map_mul,P.property.2 u,Q.property.2 u]⟩

theorem marking_piece_pair101 (P Q : MarkingCharts100 F E) :
    markingPiece100 (markingProduct101 P Q) = markingPiece100 P ⊓ markingPiece100 Q := by
  ext x
  exact marking_intersection99 (P := P.val) (Q := Q.val) x.val

theorem marking_pair_divisors101 (P Q : MarkingCharts100 F E) :
    P.val ∣ (markingProduct101 P Q).val ∧ Q.val ∣ (markingProduct101 P Q).val :=
  ⟨dvd_mul_right _ _,dvd_mul_left _ _⟩

#print axioms marking_piece_pair101
end Q473Plus.Lie.Grid.Model
