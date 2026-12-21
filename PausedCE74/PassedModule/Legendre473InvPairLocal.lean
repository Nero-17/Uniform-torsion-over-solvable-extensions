import Legendre473InversePair
import Legendre473InverseSlopeParam

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] [Algebra ℚ R]
    (p q : Chart false →ₐ[ℚ] R)

def invPairDen := q (y false) - p (y false)
abbrev invPairFirst := Localization.Away (invPairDen p q)
def invPairBase : R →ₐ[ℚ] invPairFirst p q :=
  IsScalarTower.toAlgHom ℚ R (invPairFirst p q)
def invPairJ : invPairFirst p q :=
  IsLocalization.Away.invSelf (S := invPairFirst p q) (invPairDen p q)
def invPairNum : invPairFirst p q :=
  inversePairA (invPairBase p q (p (x false))) (invPairBase p q (q (x false)))
    ((invPairBase p q (q (x false)) - invPairBase p q (p (x false))) * invPairJ p q)
abbrev invPairSecond := Localization.Away (invPairNum p q)

def invPairLocalEval : Chart true →ₐ[ℚ] invPairSecond p q := by
  let i := invPairBase p q
  let k := IsScalarTower.toAlgHom ℚ (invPairFirst p q) (invPairSecond p q)
  let f := k.comp i
  refine inversePairEval (f.comp p) (f.comp q) (k (invPairJ p q))
    (IsLocalization.Away.invSelf (S := invPairSecond p q) (invPairNum p q)) ?_ ?_
  · have h : i (invPairDen p q) * invPairJ p q = 1 :=
      IsLocalization.Away.mul_invSelf (S := invPairFirst p q) (invPairDen p q)
    simpa only [f, AlgHom.comp_apply, invPairDen, map_mul, map_sub, map_one] using
      congrArg k h
  · have h : k (invPairNum p q) *
        IsLocalization.Away.invSelf (S := invPairSecond p q) (invPairNum p q) = 1 :=
      IsLocalization.Away.mul_invSelf (S := invPairSecond p q) (invPairNum p q)
    simpa only [f, i, AlgHom.comp_apply, invPairNum, inversePairA, map_add,
      map_sub, map_mul, map_pow, map_one, map_ofNat] using h

def invPairLocalSpec :=
  Spec.map (CommRingCat.ofHom (invPairLocalEval p q).toRingHom) ≫ legendreInr

theorem invPairAtInverse (j e : R)
    (hj : (q (y false)-p (y false))*j = 1)
    (he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*e = 1)
    (hx : q (x false) = p (x false)) :
    inversePairEval p q j e hj he (x true) = 0 ∧
      inversePairEval p q j e hj he (y true) = 0 := by
  unfold inversePairEval
  rw [chartEval_x, chartEval_y]
  simp [hx, inversePairC]

theorem invPairParameterAgreement (a b c d j k : R)
    (hc : c^2 = a*(a-1)*(a-3)) (hd : d^2 = b*(b-1)*(b-3))
    (hj : (d-c)*j = 1) (hk : inverseCubicDiff a b*k = 1) :
    (b-a)*j = (d+c)*k := by
  calc
    _ = (b-a)*j*(inverseCubicDiff a b*k) := by rw [hk, mul_one]
    _ = ((b-a)*inverseCubicDiff a b)*j*k := by ring
    _ = (d+c)*((d-c)*j)*k := by rw [← inverseCubicDiff_identity a b c d hc hd]; ring
    _ = _ := by rw [hj, mul_one]

end Q473.Legendre473
