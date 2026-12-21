import Legendre473SignOver
import Legendre473TranslatePoint

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473Plus.Lie
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K]

theorem signOver_fieldChart {b : Bool} (f : Chart b →ₐ[ℚ] K) :
    fieldChart f ≫ signOver = fieldChart (f.comp (signChart b)) := by
  apply Over.OverMorphism.ext
  change (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ legendreIn b) ≫ signScheme =
    Spec.map (CommRingCat.ofHom (f.comp (signChart b)).toRingHom) ≫ legendreIn b
  rw [Category.assoc, signScheme_chart, ← Category.assoc, signSpec, ← Spec.map_comp]
  rfl

theorem signOver_fieldPoint_flip (p : Option (FinitePoint K)) :
    fieldPoint p ≫ signOver = fieldPoint (p.map FinitePoint.flip) := by
  cases p with
  | none =>
    change fieldChart (infinityEval K) ≫ signOver = fieldChart (infinityEval K)
    rw [signOver_fieldChart]
    apply congrArg (fun f : Chart true →ₐ[ℚ] K => fieldChart f)
    apply infinityEval_unique
    simp [infinityEval, chartEval_x]
  | some p =>
    change fieldChart ((finiteEquiv K).symm p) ≫ signOver =
      fieldChart ((finiteEquiv K).symm (FinitePoint.flip p))
    rw [signOver_fieldChart]
    apply congrArg (fun f : Chart false →ₐ[ℚ] K => fieldChart f)
    apply (finiteEquiv K).injective
    rw [Equiv.apply_symm_apply]
    have h := (finiteEquiv K).apply_symm_apply p
    apply Subtype.ext
    apply Prod.ext
    · change ((finiteEquiv K).symm p) (signChart false (x false)) = p.val.1
      rw [signChart_x]
      exact congrArg (fun t : FinitePoint K => t.val.1) h
    · change ((finiteEquiv K).symm p) (signChart false (y false)) = -p.val.2
      rw [signChart_y, map_neg]
      exact congrArg (fun t : FinitePoint K => -t.val.2) h

theorem signOver_fieldPoint_neg [CharZero K] (p : Option (FinitePoint K)) :
    fieldPoint p ≫ signOver = fieldPoint ((pointEquiv K).symm (-(pointEquiv K p))) := by
  rw [signOver_fieldPoint_flip]
  apply congrArg (fun t : Option (FinitePoint K) => fieldPoint t)
  apply (pointEquiv K).injective
  rw [Equiv.apply_symm_apply]
  cases p with
  | none =>
    change (0 : (terminal19Curve.baseChange K).toAffine.Point) = -0
    exact neg_zero.symm
  | some p => exact actual_point_flip K p

end Q473.Legendre473