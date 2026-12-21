import MarkingPairTargetNative103
namespace Q473Plus.Lie.Grid.Model
open AlgebraicGeometry CategoryTheory
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

theorem marking_triple_target103 (P Q R : MarkingCharts100 F E) :
    ∃ m : markingTarget102 (markingProduct101 (markingProduct101 P Q) R) ⟶
        markingTarget102 (markingProduct101 Q R),
      m ≫ markingLeft103 Q R =
        markingLeft103 (markingProduct101 P Q) R ≫ markingRight103 P Q ∧
      m ≫ markingRight103 Q R = markingRight103 (markingProduct101 P Q) R := by
  let T := markingProduct101 (markingProduct101 P Q) R
  have h : (markingProduct101 Q R).val ∣ T.val := by
    change Q.val * R.val ∣ P.val * Q.val * R.val
    rw [mul_assoc]
    exact dvd_mul_left _ _
  refine ⟨markingTargetMap102 (P := markingProduct101 Q R) (Q := T) h,?_,?_⟩
  · exact (marking_target_comp102 (P := Q) (Q := markingProduct101 Q R) (T := T)
        (marking_pair_divisors101 Q R).1 h).trans
      (marking_target_comp102 (P := Q) (Q := markingProduct101 P Q) (T := T)
        (marking_pair_divisors101 P Q).2 (marking_pair_divisors101 (markingProduct101 P Q) R).1).symm
  · exact marking_target_comp102 (P := R) (Q := markingProduct101 Q R) (T := T)
      (marking_pair_divisors101 Q R).2 h

#print axioms marking_triple_target103
end Q473Plus.Lie.Grid.Model
