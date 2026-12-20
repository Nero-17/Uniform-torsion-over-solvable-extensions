import Legendre473GlueScheme
import Legendre473ConnectedCover

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory MvPolynomial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private def evaluateOne : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval ![(1 : ℚ), 0]

private theorem evaluateOne_eq : evaluateOne (equation false) = 0 := by
  have hx : evaluateOne (X 0) = 1 := by
    unfold evaluateOne
    rw [MvPolynomial.aeval_X]
    rfl
  have hy : evaluateOne (X 1) = 0 := by
    unfold evaluateOne
    rw [MvPolynomial.aeval_X]
    rfl
  change evaluateOne (X 1 ^ 2 - X 0 * (X 0 - 1) * (X 0 - 3)) = 0
  rw [map_sub, map_pow, hy, map_mul, map_mul, map_sub, hx, map_one, sub_self,
    mul_zero, zero_mul, sq, zero_mul, sub_zero]

private theorem evaluateOne_zero (p : MvPolynomial (Fin 2) ℚ)
    (hp : p ∈ Ideal.span {equation false}) : evaluateOne p = 0 := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp
  rw [hq, map_mul, evaluateOne_eq, zero_mul]

private def chartAtOne : Chart false →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ (Ideal.span {equation false}) evaluateOne evaluateOne_zero

private theorem chartAtOne_unit : IsUnit (chartAtOne (x false)) := by
  change IsUnit (evaluateOne (X 0))
  simp [evaluateOne]

def overlapAtOne : Overlap false →ₐ[ℚ] ℚ :=
  IsLocalization.Away.liftAlgHom (x false) chartAtOne_unit

def overlapSection : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of (Overlap false)) :=
  Spec.map (CommRingCat.ofHom overlapAtOne.toRingHom)

theorem overlapSection_glue :
    (overlapSection ≫ glueLeft) ≫ legendreInl =
      (overlapSection ≫ glueRight) ≫ legendreInr := by
  rw [Category.assoc, Category.assoc, legendre_glue]

theorem overlapSection_base :
    (overlapSection ≫ glueLeft) ≫ legendreInl ≫ legendreToBase = 𝟙 _ := by
  rw [legendreInl_toBase, Category.assoc, glueLeft, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq ℚ (Chart false) (Overlap false),
    overlapSection, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  ext q
  exact overlapAtOne.commutes q

theorem legendre_connected_of_charts
    (h : ∀ b : Bool, GeometricallyConnected
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b))))) :
    GeometricallyConnected legendreToBase := by
  haveI : GeometricallyConnected (legendreInl ≫ legendreToBase) :=
    legendreInl_toBase.symm ▸ h false
  haveI : GeometricallyConnected (legendreInr ≫ legendreToBase) :=
    legendreInr_toBase.symm ▸ h true
  exact geometricallyConnected_of_two_charts legendreInl legendreInr legendreToBase
    legendre_jointly_surjective (overlapSection ≫ glueLeft) (overlapSection ≫ glueRight)
    overlapSection_glue overlapSection_base

end Q473.Legendre473
