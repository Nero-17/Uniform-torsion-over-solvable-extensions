import Mathlib

open CategoryTheory
namespace AlgebraicGeometry.Q473Proj2832

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]

noncomputable section

/-- The quotient is by the kernel of the actual map on sections. -/
def imageSections (U : Y.affineOpens) :
    Γ(f.image, f.imageι ⁻¹ᵁ U) ≃+* (Γ(Y, U) ⧸ RingHom.ker (f.app U).hom) :=
  (f.ker.subschemeObjIso U).commRingCatIsoToRingEquiv.trans
    (Ideal.quotEquivOfEq (f.ker_apply U))

set_option backward.isDefEq.respectTransparency false in
theorem imageSections_app (U : Y.affineOpens) (s : Γ(Y, U)) :
    imageSections f U (f.imageι.app U s) =
      Ideal.Quotient.mk (RingHom.ker (f.app U).hom) s := by
  let e := (f.ker.subschemeObjIso U).commRingCatIsoToRingEquiv
  change Ideal.quotEquivOfEq (f.ker_apply U) (e (f.ker.subschemeι.app U s)) = _
  rw [f.ker.subschemeι_app U]
  change Ideal.quotEquivOfEq (f.ker_apply U)
      (e (e.symm (Ideal.Quotient.mk (f.ker.ideal U) s))) = _
  rw [e.apply_symm_apply, Ideal.quotEquivOfEq_mk]

theorem imageSections_symm_mk (U : Y.affineOpens) (s : Γ(Y, U)) :
    (imageSections f U).symm (Ideal.Quotient.mk (RingHom.ker (f.app U).hom) s) =
      f.imageι.app U s := by
  rw [← imageSections_app f U s, RingEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
theorem image_reduced [IsReduced X] : IsReduced f.image := by
  have red (U : Y.affineOpens) :
      _root_.IsReduced (Γ(Y, U) ⧸ f.ker.ideal U) := by
    let e := (f.ker.subschemeObjIso U).commRingCatIsoToRingEquiv
    exact isReduced_of_injective
      ((f.toImage.app (f.imageι ⁻¹ᵁ U)).hom.comp e.symm.toRingHom)
      ((f.toImage_app_injective U).comp e.symm.injective)
  have inst (i : f.ker.subschemeCover.openCover.I₀) :
      IsReduced (f.ker.subschemeCover.openCover.X i) := by
    let U : Y.affineOpens := i
    change IsReduced (Spec (CommRingCat.of (Γ(Y, U) ⧸ f.ker.ideal U)))
    apply (affine_isReduced_iff _).mpr
    exact red U
  exact IsReduced.of_openCover _ f.ker.subschemeCover.openCover

theorem image_integral [IsIntegral X] : IsIntegral f.image := by
  have hirr : IrreducibleSpace f.image := by
    rw [irreducibleSpace_def]
    convert
      ((IrreducibleSpace.isIrreducible_univ X).image _
        f.toImage.continuous.continuousOn).closure
    simpa using f.toImage.denseRange.closure_range.symm
  have hred : IsReduced f.image := image_reduced f
  exact isIntegral_of_irreducibleSpace_of_isReduced _

#print axioms image_integral
#print axioms imageSections_app
#print axioms imageSections_symm_mk

end
end AlgebraicGeometry.Q473Proj2832
