import Legendre473GlueScheme
import Legendre473BaseEval

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem legendre_inr_to_inl {K : Type} [Field K] [Algebra ℚ K]
    (f : Chart true →ₐ[ℚ] K) (hx : f (x true) ≠ 0) :
    ∃ g : Chart false →ₐ[ℚ] K,
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ legendreInr =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ legendreInl := by
  have hu : IsUnit (f (x true)) := isUnit_iff_ne_zero.mpr hx
  let F : Overlap true →ₐ[ℚ] K := IsLocalization.Away.liftAlgHom (x true) hu
  let G : Overlap false →ₐ[ℚ] K := F.comp (overlapEquiv false).symm.toAlgHom
  let g := G.comp (IsScalarTower.toAlgHom ℚ (Chart false) (Overlap false))
  let p := Spec.map (CommRingCat.ofHom G.toRingHom)
  have hr : p ≫ glueRight = Spec.map (CommRingCat.ofHom f.toRingHom) := by
    rw [glueRight, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    change CommRingCat.ofHom
      ((G.toRingHom.comp (overlapEquiv false).toRingEquiv.toRingHom).comp
        (algebraMap (Chart true) (Overlap true))) = CommRingCat.ofHom f.toRingHom
    apply congrArg (fun h : Chart true →+* K => CommRingCat.ofHom h)
    apply RingHom.ext
    intro a
    change F ((overlapEquiv false).symm ((overlapEquiv false)
      (algebraMap (Chart true) (Overlap true) a))) = f a
    rw [AlgEquiv.symm_apply_apply]
    unfold F
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  have hl : p ≫ glueLeft = Spec.map (CommRingCat.ofHom g.toRingHom) := by
    rw [glueLeft, ← Spec.map_comp]
    rfl
  refine ⟨g, ?_⟩
  rw [← hr, ← hl, Category.assoc, Category.assoc, legendre_glue]

end Q473.Legendre473
