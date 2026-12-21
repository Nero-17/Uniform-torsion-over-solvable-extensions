import MarkingPairTargetNative103
namespace Q473Plus.Lie.Grid.Model
open AlgebraicGeometry CategoryTheory
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

theorem marking_third_face106 (P Q R : MarkingCharts100 F E) :
    ∃ m : markingTarget102 (markingProduct101 (markingProduct101 P Q) R) ⟶
        markingTarget102 (markingProduct101 P R),
      m ≫ markingLeft103 P R =
        markingLeft103 (markingProduct101 P Q) R ≫ markingLeft103 P Q ∧
      m ≫ markingRight103 P R = markingRight103 (markingProduct101 P Q) R := by
  let T := markingProduct101 (markingProduct101 P Q) R
  have h : (markingProduct101 P R).val ∣ T.val := by
    change P.val * R.val ∣ P.val * Q.val * R.val
    rw [mul_right_comm]
    exact dvd_mul_right _ _
  refine ⟨markingTargetMap102 (P := markingProduct101 P R) (Q := T) h,?_,?_⟩
  · exact (marking_target_comp102 (P := P) (Q := markingProduct101 P R) (T := T)
        (marking_pair_divisors101 P R).1 h).trans
      (marking_target_comp102 (P := P) (Q := markingProduct101 P Q) (T := T)
        (marking_pair_divisors101 P Q).1 (marking_pair_divisors101 (markingProduct101 P Q) R).1).symm
  · exact marking_target_comp102 (P := R) (Q := markingProduct101 P R) (T := T)
      (marking_pair_divisors101 P R).2 h

#print axioms marking_third_face106
end Q473Plus.Lie.Grid.Model
