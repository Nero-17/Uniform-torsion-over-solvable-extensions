import Q473Plus.Effect.CoordinateCut
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I : Type}
local instance primeHere (x : projective I) : (primeAt x).IsPrime := x.isPrime

theorem coord_mul (x : projective I) (i j k : I) (hj : x ∈ coordOpen j)
    (hk : x ∈ coordOpen k) :
    coordVal x i j hj * coordVal x j k hk = coordVal x i k hk := by
  apply HomogeneousLocalization.val_injective
  rw [val_mul]
  unfold coordVal
  rw [val_mk,val_mk,val_mk,Localization.mk_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [Submonoid.coe_mul,Submonoid.coe_one,one_mul]
  ring

theorem ratio_mul (x : projective I) (i j k : I) (hj : x ∈ coordOpen j)
    (hk : x ∈ coordOpen k) :
    (projective I).presheaf.germ _ x hj (coordRatio i j) *
    (projective I).presheaf.germ _ x hk (coordRatio j k) =
    (projective I).presheaf.germ _ x hk (coordRatio i k) := by
  apply (Proj.stalkIso (grading I) x).commRingCatIsoToRingEquiv.injective
  change (Proj.stalkIso (grading I) x).hom (_ * _) = (Proj.stalkIso (grading I) x).hom _
  rw [map_mul,coord_germ,coord_germ,coord_germ]
  exact coord_mul _ _ _ _ _ _
end
end Q473Plus.Effect.Payload
