import MarkingTargetIdNative107
import MarkingPairTargetNative103
namespace Q473Plus.Lie.Grid.Model
open AlgebraicGeometry CategoryTheory
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

theorem marking_target_swap107 (P Q : MarkingCharts100 F E) :
    ∃ e : markingTarget102 (markingProduct101 P Q) ≅ markingTarget102 (markingProduct101 Q P),
      e.hom ≫ markingLeft103 Q P = markingRight103 P Q ∧
      e.hom ≫ markingRight103 Q P = markingLeft103 P Q := by
  let A := markingProduct101 P Q
  let B := markingProduct101 Q P
  have h : B.val ∣ A.val := by
    change Q.val * P.val ∣ P.val * Q.val
    rw [mul_comm] <;> exact dvd_refl _
  have k : A.val ∣ B.val := by
    change P.val * Q.val ∣ Q.val * P.val
    rw [mul_comm] <;> exact dvd_refl _
  refine ⟨⟨markingTargetMap102 (P := B) (Q := A) h,
    markingTargetMap102 (P := A) (Q := B) k,?_,?_⟩,?_,?_⟩
  · exact (marking_target_comp102 (P := A) (Q := B) (T := A) k h).trans
      (marking_target_id107 A)
  · exact (marking_target_comp102 (P := B) (Q := A) (T := B) h k).trans
      (marking_target_id107 B)
  · exact marking_target_comp102 (P := Q) (Q := B) (T := A) (marking_pair_divisors101 Q P).1 h
  · exact marking_target_comp102 (P := P) (Q := B) (T := A) (marking_pair_divisors101 Q P).2 h

#print axioms marking_target_swap107
end Q473Plus.Lie.Grid.Model
