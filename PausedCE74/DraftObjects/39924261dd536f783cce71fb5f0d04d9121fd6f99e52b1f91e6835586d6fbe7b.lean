import Legendre473AddEval
import Legendre473GlueScheme

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

theorem tangent_on_finite_chart {R : Type} [CommRing R] (a c m : R)
    (h : c ^ 2 = a * (a - 1) * (a - 3))
    (hm : 2 * c * m = 3 * a ^ 2 - 8 * a + 3) :
    let u := m ^ 2 + 4 - 2 * a
    (m * (a - u) - c) ^ 2 = u * (u - 1) * (u - 3) := by
  dsimp only
  linear_combination h + (m ^ 2 + 4 - 3 * a) * hm

abbrev TangentRing := Localization.Away (2 * y false)

def tangentChartMap : Chart false →ₐ[ℚ] TangentRing :=
  IsScalarTower.toAlgHom ℚ (Chart false) TangentRing

def tangentSlope : TangentRing :=
  (3 * tangentChartMap (x false) ^ 2 - 8 * tangentChartMap (x false) + 3) *
    IsLocalization.Away.invSelf (S := TangentRing) (2 * y false)

theorem tangentSlope_eq :
    2 * tangentChartMap (y false) * tangentSlope =
       3 * tangentChartMap (x false) ^ 2 - 8 * tangentChartMap (x false) + 3 := by
  have hi : 2 * tangentChartMap (y false) *
      IsLocalization.Away.invSelf (S := TangentRing) (2 * y false) = 1 := by
    have hmap : tangentChartMap (2 * y false) = 2 * tangentChartMap (y false) := by simp only [map_mul, map_ofNat]
    rw [← hmap]
    exact IsLocalization.Away.mul_invSelf (S := TangentRing) (2 * y false)
  unfold tangentSlope
  rw [mul_left_comm, hi, mul_one]

def tangentEval : Chart false →ₐ[ℚ] TangentRing :=
  let u := tangentSlope ^ 2 + 4 - 2 * tangentChartMap (x false)
  finiteEval u (tangentSlope * (tangentChartMap (x false) - u) - tangentChartMap (y false))
    (tangent_on_finite_chart _ _ _ (finite_relation tangentChartMap) tangentSlope_eq)

theorem tangentEval_equation :
    tangentEval (y false) ^ 2 = tangentEval (x false) *
      (tangentEval (x false) - 1) * (tangentEval (x false) - 3) :=
  finite_relation tangentEval

def diagonalTangentMorphism :=
  Spec.map (CommRingCat.ofHom tangentEval.toRingHom) ≫ legendreInl

end Q473.Legendre473

