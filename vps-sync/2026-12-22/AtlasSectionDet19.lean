import Q473Plus.Effect.DetFormula
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n m : ℕ}

theorem sectionFrameInverse19 (x : Fin n → F)
    (M : Matrix (Fin m) (Fin m) (Formula K (Fin n)))
    (h : chartExpression x (detFormula M) ≠ 0) :
    ∃ B : Matrix (Fin m) (Fin m) F,
      M.map (chartExpression x) * B = 1 ∧ B * M.map (chartExpression x) = 1 := by
  rw [detFormula_eval] at h
  exact ⟨(M.map (chartExpression x))⁻¹, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)⟩

theorem sectionFrameOverlap19 (x : Fin n → F)
    (A B : Matrix (Fin m) (Fin m) (Formula K (Fin n)))
    (a b : Formula K (Fin n))
    (ha : chartExpression x (detFormula A) ≠ 0)
    (hb : chartExpression x (detFormula B) ≠ 0) :
    chartExpression x a / (A.map (chartExpression x)).det =
      chartExpression x b / (B.map (chartExpression x)).det ↔
    chartExpression x (.sub (.mul a (detFormula B)) (.mul b (detFormula A))) = 0 := by
  rw [detFormula_eval] at ha hb
  rw [div_eq_div_iff ha hb]
  change _ ↔ chartExpression x a * chartExpression x (detFormula B) -
    chartExpression x b * chartExpression x (detFormula A) = 0
  rw [detFormula_eval, detFormula_eval, sub_eq_zero]

#print axioms sectionFrameInverse19
#print axioms sectionFrameOverlap19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
