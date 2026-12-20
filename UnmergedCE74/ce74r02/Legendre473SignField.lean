import Legendre473SignOver
import Legendre473BaseCoordinates

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra ℚ K]

theorem sign_field_chart {b : Bool} (f : Chart b →ₐ[ℚ] K) :
    fieldChart f ≫ signOver = fieldChart (f.comp (signChart b)) := by
  apply Over.OverMorphism.ext
  change (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ legendreIn b) ≫ signScheme =
    Spec.map (CommRingCat.ofHom (f.comp (signChart b)).toRingHom) ≫ legendreIn b
  rw [Category.assoc, signScheme_chart, ← Category.assoc, signSpec, ← Spec.map_comp]
  rfl

theorem sign_field_finite (p : FinitePoint K) :
    fieldPoint (some p) ≫ signOver = fieldPoint (some (FinitePoint.flip p)) := by
  rw [fieldPoint, fieldPoint, sign_field_chart]
  apply congrArg (fun f : Chart false →ₐ[ℚ] K => fieldChart f)
  change (chartEval false p.val.1 p.val.2 (finitePoint_relation p)).comp (signChart false) =
    chartEval false p.val.1 (-p.val.2) (finitePoint_relation (FinitePoint.flip p))
  apply chart_ext <;> simp

theorem sign_field_infinity :
    fieldPoint (K := K) none ≫ signOver = fieldPoint (K := K) none := by
  rw [fieldPoint, sign_field_chart]
  apply congrArg (fun f : Chart true →ₐ[ℚ] K => fieldChart f)
  apply infinityEval_unique
  simp [infinityEval]

theorem sign_field_all (p : Option (FinitePoint K)) :
    fieldPoint p ≫ signOver = fieldPoint (p.map FinitePoint.flip) := by
  cases p with
  | none => exact sign_field_infinity
  | some p => exact sign_field_finite p

end Q473.Legendre473
