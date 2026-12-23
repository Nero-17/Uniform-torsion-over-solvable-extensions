import Mathlib

open AlgebraicGeometry CategoryTheory TopCat
universe u

namespace Q473.CE74

variable {A : CommRingCat.{u}} (M : ModuleCat.{u} A) (p : PrimeSpectrum.Top A)

noncomputable def affineStalk2842 :
    ↑((tilde M).presheaf.stalk p) ≃ₗ[A] LocalizedModule p.asIdeal.primeCompl M :=
  (IsLocalizedModule.iso p.asIdeal.primeCompl (tilde.toStalk M p).hom).symm

theorem affineStalk2842_toStalk (m : M) :
    affineStalk2842 M p ((tilde.toStalk M p).hom m) = LocalizedModule.mk m 1 :=
  IsLocalizedModule.iso_symm_apply p.asIdeal.primeCompl (tilde.toStalk M p).hom m

set_option backward.isDefEq.respectTransparency false in
theorem affineStalk2842_germ (m : M) :
    affineStalk2842 M p
      (TopCat.Presheaf.germ (tilde M).presheaf ⊤ p (by simp)
        (StructureSheaf.toOpenₗ A M ⊤ m)) = LocalizedModule.mk m 1 :=
  affineStalk2842_toStalk M p m

end Q473.CE74

#print axioms Q473.CE74.affineStalk2842_germ
