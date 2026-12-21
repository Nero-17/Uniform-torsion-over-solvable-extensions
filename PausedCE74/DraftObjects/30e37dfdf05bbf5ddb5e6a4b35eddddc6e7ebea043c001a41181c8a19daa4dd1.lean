import Legendre473AddScheme

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473.Variety.Legendre473

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem shift_chart_overlap_morphism (r s t a b c d e : R)
    (hs : r + s + t = 4) (hp : r*s + r*t + s*t = 3) (hz : r*s*t = 0)
    (hc : c^2 = b*a*(a-b)*(a-3*b)) (hd : (a-r*b)*d = 1)
    (he : shiftXNum r s t a b * e = 1) :
    Spec.map (CommRingCat.ofHom (shiftEval r s t a b c d hs hp hz hc hd).toRingHom) ≫
        legendreInl =
      Spec.map (CommRingCat.ofHom (shiftRecipEval r s t hs hp hz a b c e hc he).toRingHom) ≫
        legendreInr :=
  chart_overlap_morphism
    (shiftEval r s t a b c d hs hp hz hc hd)
    (shiftRecipEval r s t hs hp hz a b c e hc he)
    (shift_chart_overlap r s t a b c d e hs hp hz hc hd he)

end Q473.Legendre473
