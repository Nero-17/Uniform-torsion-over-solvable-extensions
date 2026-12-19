import Q473Plus.Effect.ProjectiveCoordinates
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I : Type}

abbrev primeAt (x : projective I) := x.asHomogeneousIdeal.toIdeal
local instance primeAt_prime (x : projective I) : (primeAt x).IsPrime := x.isPrime

def coordVal (x : projective I) (i j : I) (h : x ∈ coordOpen j) :
    HomogeneousLocalization.AtPrime (grading I) (primeAt x) :=
  HomogeneousLocalization.mk ⟨1,⟨MvPolynomial.X i,MvPolynomial.isHomogeneous_X ℤ i⟩,
    ⟨MvPolynomial.X j,MvPolynomial.isHomogeneous_X ℤ j⟩,h⟩

theorem coord_germ (x : projective I) (i j : I) (h : x ∈ coordOpen j) :
    (Proj.stalkIso (grading I) x).hom ((projective I).presheaf.germ _ x h (coordRatio i j)) =
      coordVal x i j h := by
  exact Proj.stalkIso'_germ (grading I) (coordOpen j) x h (coordRatio i j)

theorem coord_unit (x : projective I) (i j : I) (h : x ∈ coordOpen j) :
    IsUnit (coordVal x i j h) ↔ x ∈ coordOpen i := by
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val]
  unfold coordVal
  rw [HomogeneousLocalization.val_mk,Localization.mk_eq_mk']
  exact IsLocalization.AtPrime.isUnit_mk'_iff _ (primeAt x) _ _

theorem coord_cut (i j : I) :
    coordOpen j ⊓ coordOpen i = (projective I).basicOpen (coordRatio i j) := by
  apply SetLike.ext
  intro x
  rw [Scheme.mem_basicOpen'']
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    have u := (coord_unit x i j h).mpr g
    rw [← coord_germ] at u
    have v := u.map (Proj.stalkIso (grading I) x).inv.hom
    simpa using v
  · rintro ⟨h,u⟩
    refine ⟨h,(coord_unit x i j h).mp ?_⟩
    rw [← coord_germ]
    exact u.map (Proj.stalkIso (grading I) x).hom.hom
end
end Q473Plus.Effect.Payload
