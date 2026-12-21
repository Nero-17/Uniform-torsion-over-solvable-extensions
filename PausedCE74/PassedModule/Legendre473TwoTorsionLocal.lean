import Legendre473InverseSlopeParam
import Legendre473ReciprocalIdentity
import Legendre473BaseEval

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry MvPolynomial

variable {R : Type} [CommRing R] [Algebra ℚ R]

def twoTorsionRecipEval (a b c d t j : R)
    (hc : c^2 = a*(a-1)*(a-3)) (hs : t*(d-c) = b-a)
    (hd : t*cubicDifference a b = c+d) (hj : (1+(4-a-b)*t^2)*j = 1) :
    Chart true →ₐ[ℚ] R :=
  chartEval true (t^2*j) (t*(a*t^2-(1+(4-a-b)*t^2)-c*t^3)*j^2) (by
    have h := reciprocal_chart_equation a b c d t j hc hs hd hj
    dsimp only at h
    simpa [equation] using sub_eq_zero.mpr h)

variable (a b c d : R)

def twoTorsionNorm : inverseSlopeRing a b :=
  1 + (4 - algebraMap R (inverseSlopeRing a b) a -
    algebraMap R (inverseSlopeRing a b) b) * inverseSlopeParam a b c d ^ 2

abbrev twoTorsionLocal := Localization.Away (twoTorsionNorm a b c d)

set_option backward.isDefEq.respectTransparency false in
def twoTorsionLocalEval (hc : c^2 = a*(a-1)*(a-3))
    (hd : d^2 = b*(b-1)*(b-3)) :
    Chart true →ₐ[ℚ] twoTorsionLocal a b c d := by
  let f := algebraMap R (inverseSlopeRing a b)
  let g := algebraMap (inverseSlopeRing a b) (twoTorsionLocal a b c d)
  let t := inverseSlopeParam a b c d
  have hs : t * (f d - f c) = f b - f a := by
    rw [mul_comm, ← map_sub, ← map_sub]
    exact inverseSlopeParam_relation a b c d hc hd
  have he : t * cubicDifference (f a) (f b) = f c + f d := by
    have hD : cubicDifference (f a) (f b) = f (inverseCubicDiff a b) := by
      simp only [cubicDifference, inverseCubicDiff, map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hD, mul_comm, add_comm, ← map_add]
    exact inverseSlopeParam_den a b c d
  refine twoTorsionRecipEval (g (f a)) (g (f b)) (g (f c)) (g (f d)) (g t)
    (IsLocalization.Away.invSelf (S := twoTorsionLocal a b c d) (twoTorsionNorm a b c d))
    ?_ ?_ ?_ ?_
  · simpa only [map_pow, map_mul, map_sub, map_one, map_ofNat] using
      congrArg g (congrArg f hc)
  · simpa only [map_mul, map_sub] using congrArg g hs
  · simpa only [cubicDifference, map_pow, map_mul, map_sub, map_add, map_ofNat] using congrArg g he
  · have hn : g (twoTorsionNorm a b c d) = 1 + (4-g (f a)-g (f b))*(g t)^2 := by
      simp only [twoTorsionNorm, map_one, map_add, map_mul, map_sub, map_ofNat, map_pow, f, t]
    rw [← hn]
    exact IsLocalization.Away.mul_invSelf (S := twoTorsionLocal a b c d) (twoTorsionNorm a b c d)

def twoTorsionLocalMorphism (hc : c^2 = a*(a-1)*(a-3))
    (hd : d^2 = b*(b-1)*(b-3)) :=
  Spec.map (CommRingCat.ofHom (twoTorsionLocalEval a b c d hc hd).toRingHom) ≫ legendreInr

end Q473.Legendre473
