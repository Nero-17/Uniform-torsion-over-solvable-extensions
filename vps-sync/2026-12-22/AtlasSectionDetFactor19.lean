import AtlasSectionDet19
import Q473Plus.Effect.ChartSectionSpace
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas

theorem sectionFrameDetFactor19 {K S J : Type} [Field K] [Field S] [Algebra K S]
    {n m : ℕ} (x : Fin n → S) (h t : J → Sˣ) (e : ℤ) (i j : J)
    (A B : Matrix (Fin m) (Fin m) (Formula K (Fin n)))
    (a b : Formula K (Fin n))
    (hi : chartExpression x (detFormula A) = chartFactor h t (-1,e) i)
    (hj : chartExpression x (detFormula B) = chartFactor h t (-1,e) j) :
    chartExpression x b * chartFactor h t (-1,e) i =
      chartExpression x a * chartFactor h t (-1,e) j ↔
    chartExpression x (.sub (.mul a (detFormula B)) (.mul b (detFormula A))) = 0 := by
  have ha : chartExpression x (detFormula A) ≠ 0 := by
    rw [hi]
    exact (h i ^ (-1 : ℤ) * t i ^ e : Sˣ).ne_zero
  have hb : chartExpression x (detFormula B) ≠ 0 := by
    rw [hj]
    exact (h j ^ (-1 : ℤ) * t j ^ e : Sˣ).ne_zero
  rw [← sectionFrameOverlap19 x A B a b ha hb]
  rw [detFormula_eval] at hi hj ha hb
  rw [div_eq_div_iff ha hb, hi, hj]
  exact eq_comm

#print axioms sectionFrameDetFactor19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
