import Legendre473AddEval
import Legendre473AddScheme

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] [Algebra ℚ R]
    (p q : Chart false →ₐ[ℚ] R)

abbrev secantOpenRing := Localization.Away (q (x false) - p (x false))

def secantOpenEval : Chart false →ₐ[ℚ] secantOpenRing p q := by
  let i := IsScalarTower.toAlgHom ℚ R (secantOpenRing p q)
  refine secantEval (i.comp p) (i.comp q)
    (IsLocalization.Away.invSelf (S := secantOpenRing p q) (q (x false) - p (x false))) ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← map_sub]
  exact IsLocalization.Away.mul_invSelf (S := secantOpenRing p q) (q (x false) - p (x false))

theorem secantOpen_equation :
    secantOpenEval p q (y false) ^ 2 =
      secantOpenEval p q (x false) * (secantOpenEval p q (x false) - 1) *
        (secantOpenEval p q (x false) - 3) :=
  finite_relation (secantOpenEval p q)

def secantOpenMorphism :=
  Spec.map (CommRingCat.ofHom (secantOpenEval p q).toRingHom) ≫ legendreInl

end Q473.Legendre473

