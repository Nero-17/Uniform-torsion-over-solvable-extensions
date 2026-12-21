import Legendre473SecantOpenMorphism

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] [Algebra ℚ R]
    (p q : Chart false →ₐ[ℚ] R)

theorem secantOpenMorphism_pullback {S : Type} [CommRing S] [Algebra ℚ S]
    (u : secantOpenRing p q →ₐ[ℚ] S) :
    Spec.map (CommRingCat.ofHom u.toRingHom) ≫ secantOpenMorphism p q =
      Spec.map (CommRingCat.ofHom (u.comp (secantOpenEval p q)).toRingHom) ≫
        legendreInl := by
  rw [secantOpenMorphism, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem secantOpenMorphism_denominator {S : Type} [CommRing S] [Algebra ℚ S]
    (u : secantOpenRing p q →ₐ[ℚ] S) :
    IsUnit (u (algebraMap R (secantOpenRing p q) (q (x false))) -
      u (algebraMap R (secantOpenRing p q) (p (x false)))) := by
  rw [← map_sub, ← map_sub]
  apply IsUnit.map u
  exact isUnit_iff_exists_inv.mpr ⟨_,
    IsLocalization.Away.mul_invSelf (S := secantOpenRing p q) (q (x false) - p (x false))⟩

end Q473.Legendre473
