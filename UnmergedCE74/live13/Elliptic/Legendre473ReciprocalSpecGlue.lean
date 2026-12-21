import Legendre473ReciprocalOverlap
import Legendre473GlueScheme

namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

theorem reciprocal_overlap_spec {R : Type} [CommRing R] [Algebra ℚ R]
    (a b c d j k e f : R)
    (hc : c^2 = a*(a-1)*(a-3)) (hd : d^2 = b*(b-1)*(b-3))
    (hj : (d-c)*j = 1) (hk : cubicDifference a b*k = 1)
    (he : (1+(4-a-b)*((b-a)*j)^2)*e = 1)
    (hf : (1+(4-a-b)*((c+d)*k)^2)*f = 1)
    (P Q : Chart true →ₐ[ℚ] R)
    (px : P (x true) = ((b-a)*j)^2*e)
    (py : P (y true) =
      (((b-a)*j)*(a*((b-a)*j)^2-(1+(4-a-b)*((b-a)*j)^2))-
        c*((b-a)*j)^4)*e^2)
    (qx : Q (x true) = ((c+d)*k)^2*f)
    (qy : Q (y true) =
      ((c+d)*k)*(a*((c+d)*k)^2-(1+(4-a-b)*((c+d)*k)^2)-
        c*((c+d)*k)^3)*f^2) :
    Spec.map (CommRingCat.ofHom P.toRingHom) ≫ legendreInr =
      Spec.map (CommRingCat.ofHom Q.toRingHom) ≫ legendreInr := by
  have h := reciprocal_coordinates_overlap a b c d j k e f hc hd hj hk he hf
  have hPQ : P = Q := by
    apply chart_ext
    · exact px.trans (h.1.trans qx.symm)
    · exact py.trans (h.2.trans qy.symm)
  rw [hPQ]

end Q473.Legendre473
