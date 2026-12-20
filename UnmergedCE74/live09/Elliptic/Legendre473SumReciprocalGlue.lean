import Legendre473ReciprocalOverlap
import Legendre473AddScheme

namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem sum_reciprocal_slope (a b c d j k : R)
    (hj : (c+d)*j = 1) (hk : cubicDifference a b*k = 1) :
    (cubicDifference a b*j)*((c+d)*k) = 1 := by
  calc
    _ = ((c+d)*j)*(cubicDifference a b*k) := by ring
    _ = 1 := by rw [hj, hk, one_mul]

theorem sum_reciprocal_morphism (f : Chart false →ₐ[ℚ] R) (g : Chart true →ₐ[ℚ] R)
    (a b c d j k e : R)
    (hj : (c+d)*j = 1) (hk : cubicDifference a b*k = 1)
    (he : (1+(4-a-b)*((c+d)*k)^2)*e = 1)
    (fx : f (x false) = (cubicDifference a b*j)^2 + 4 - a - b)
    (fy : f (y false) = (cubicDifference a b*j)*(a-f (x false))-c)
    (gx : g (x true) = ((c+d)*k)^2*e)
    (gy : g (y true) = ((c+d)*k)*(a*((c+d)*k)^2-
      (1+(4-a-b)*((c+d)*k)^2)-c*((c+d)*k)^3)*e^2) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ legendreInl =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ legendreInr := by
  have ht := sum_reciprocal_slope a b c d j k hj hk
  have hu : f (x false)*((c+d)*k)^2 = 1+(4-a-b)*((c+d)*k)^2 := by
    rw [fx]
    linear_combination (cubicDifference a b*j*((c+d)*k)+1)*ht
  apply chart_overlap_morphism f g
  apply factor_chart_overlap
  · rw [gx, ← mul_assoc, hu, he]
  · rw [gy, fy, gx, ← hu]
    linear_combination -((a-f (x false))*((c+d)*k)^3*e^2)*ht

end Q473.Legendre473
