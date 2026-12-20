import Legendre473SecantOpenMorphism
import Legendre473ReciprocalIdentity

namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem secant_reciprocal_xy (a b c m t j : R)
    (hmt : m*t = 1) (hj : (1+(4-a-b)*t^2)*j = 1) :
    let X := m^2+4-a-b
    let n := 1+(4-a-b)*t^2
    X * (t^2*j) = 1 ∧
      t*(a*t^2-n-c*t^3)*j^2 = (m*(a-X)-c)*(t^2*j)^2 := by
  dsimp only
  have hx : (m^2+4-a-b)*t^2 = 1+(4-a-b)*t^2 := by
    calc
      _ = (m*t)^2+(4-a-b)*t^2 := by ring
      _ = _ := by rw [hmt, one_pow]
  constructor
  · rw [← mul_assoc, hx, hj]
  · rw [← hx]
    linear_combination -((a-(m^2+4-a-b))*t^3*j^2) * hmt

theorem secant_reciprocal_glue (p q : Chart false →ₐ[ℚ] R)
    (d t j : R) (hd : (q (x false)-p (x false))*d = 1)
    (ht : t*(q (y false)-p (y false)) = q (x false)-p (x false))
    (hj : (1+(4-p (x false)-q (x false))*t^2)*j = 1)
    (g : Chart true →ₐ[ℚ] R)
    (gx : g (x true) = t^2*j)
    (gy : g (y true) = t*(p (x false)*t^2-
      (1+(4-p (x false)-q (x false))*t^2)-p (y false)*t^3)*j^2) :
    Spec.map (CommRingCat.ofHom (secantEval p q d hd).toRingHom) ≫ legendreInl =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ legendreInr := by
  have hm : ((q (y false)-p (y false))*d)*t = 1 := by
    rw [mul_comm _ t, ← mul_assoc, ht, hd]
  have h := secant_reciprocal_xy (p (x false)) (q (x false)) (p (y false))
    _ t j hm hj
  apply chart_overlap_morphism
  apply factor_chart_overlap
  · rw [(secantEval_coordinates p q d hd).1, gx]
    exact h.1
  · rw [gy, (secantEval_coordinates p q d hd).2, gx]
    exact h.2

end Q473.Legendre473
