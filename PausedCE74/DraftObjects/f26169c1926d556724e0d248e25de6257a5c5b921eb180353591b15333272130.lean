import Legendre473AddEval
import Legendre473GlueScheme

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

def cubicDifference {R : Type} [CommRing R] (a b : R) : R :=
  a^2 + a*b + b^2 - 4*(a+b) + 3

theorem cubicDifference_diag {R : Type} [CommRing R] (a : R) :
    cubicDifference a a = 3*a^2 - 8*a + 3 := by
  unfold cubicDifference
  ring

theorem sumSlope_curve {R : Type} [CommRing R] (a b c d m j : R)
    (hc : c^2 = a*(a-1)*(a-3)) (hd : d^2 = b*(b-1)*(b-3))
    (hj : (c+d)*j = 1) (hm : (c+d)*m = cubicDifference a b) :
    let u := m^2 + 4 - a - b
    (m*(a-u)-c)^2 = u*(u-1)*(u-3) := by
  unfold cubicDifference at hm
  have hs : d-c = m*(b-a) := by
    calc
      d-c = (d-c) * ((c+d)*j) := by rw [hj, mul_one]
      _ = m*(b-a) * ((c+d)*j) := by
        linear_combination j * hd - j * hc - j * (b-a) * hm
      _ = m*(b-a) := by rw [hj, mul_one]
  dsimp only
  linear_combination hc + (m^2 + 4 - 2*a - b)*hm -
    (m^2 + 4 - 2*a - b)*m*hs

abbrev sumPairRing := Chart false ⊗[ℚ] Chart false

def sumPairLeft : Chart false →ₐ[ℚ] sumPairRing := Algebra.TensorProduct.includeLeft
def sumPairRight : Chart false →ₐ[ℚ] sumPairRing := Algebra.TensorProduct.includeRight
def sumPairDen : sumPairRing := sumPairLeft (y false) + sumPairRight (y false)
abbrev sumPairOpen := Localization.Away sumPairDen

def sumPairEval : Chart false →ₐ[ℚ] sumPairOpen := by
  let i := IsScalarTower.toAlgHom ℚ sumPairRing sumPairOpen
  let p := i.comp sumPairLeft
  let q := i.comp sumPairRight
  let j := IsLocalization.Away.invSelf (S := sumPairOpen) sumPairDen
  have hj : (p (y false) + q (y false))*j = 1 := by
    change (i (sumPairLeft (y false)) + i (sumPairRight (y false))) * j = 1
    rw [← map_add]
    exact IsLocalization.Away.mul_invSelf (S := sumPairOpen) sumPairDen
  let m := cubicDifference (p (x false)) (q (x false)) * j
  have hm : (p (y false) + q (y false))*m =
      cubicDifference (p (x false)) (q (x false)) := by
    unfold m
    rw [mul_left_comm, hj, mul_one]
  let u := m^2 + 4 - p (x false) - q (x false)
  exact finiteEval u (m * (p (x false) - u) - p (y false))
    (sumSlope_curve _ _ _ _ m j (finite_relation p) (finite_relation q) hj hm)

theorem sumPairEval_equation :
    sumPairEval (y false)^2 = sumPairEval (x false) * (sumPairEval (x false)-1) *
      (sumPairEval (x false)-3) := finite_relation sumPairEval

def sumPairOpenMorphism :=
  Spec.map (CommRingCat.ofHom sumPairEval.toRingHom) ≫ legendreInl

end Q473.Legendre473
