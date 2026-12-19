import Mathlib

/-! # Schematic images of the individual projections of an integral test scheme -/

open AlgebraicGeometry CategoryTheory

namespace Q473.CountBridge

universe u

variable {T Y S : Scheme.{u}}

/-- On each affine of the target, the coordinate ring of the image embeds
    into sections on its inverse image. In particular no reduction step
    is needed for the schematic image of a reduced source. -/
theorem reduced_image (p : T ⟶ Y) [QuasiCompact p] [AlgebraicGeometry.IsReduced T] :
    AlgebraicGeometry.IsReduced p.image := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover p.image
    p.ker.subschemeCover.openCover).mpr
  intro U
  change Y.affineOpens at U
  change AlgebraicGeometry.IsReduced
    (Spec (CommRingCat.of (Γ(Y, U.1) ⧸ p.ker.ideal U)))
  apply (affine_isReduced_iff _).mpr
  exact isReduced_of_injective
    (Ideal.Quotient.lift _ (p.app U.1).hom (p.ideal_ker_le U))
    (RingHom.lift_injective_of_ker_le_ideal _ _ (by simp))

/-- Dominance gives irreducibility of the image. -/
theorem integral_schematic_image (p : T ⟶ Y) [QuasiCompact p] [IsIntegral T] :
    IsIntegral p.image := by
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨?_, reduced_image p⟩
  apply (irreducibleSpace_def _).mpr
  have h : IsIrreducible (Set.range p.toImage) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ T).image _ p.toImage.continuous.continuousOn
  change IsIrreducible (Set.univ : Set p.image)
  rw [← p.toImage.denseRange.closure_eq]
  exact h.closure

/-- All properties refer to the actual closed image of the projection.
    This version also applies with an arbitrary base scheme. -/
theorem integralImage (τ : T ⟶ S) (y : Y ⟶ S) (p : T ⟶ Y) (hp : p ≫ y = τ)
    [IsIntegral T] [QuasiCompact τ] [IsSeparated y] [QuasiCompact y]
    [LocallyOfFiniteType y] :
    IsIntegral p.image ∧ IsClosedImmersion p.imageι ∧
    Set.range p.imageι = closure (Set.range p) ∧ IsDominant p.toImage ∧
    p.toImage ≫ p.imageι = p ∧ p.toImage ≫ p.imageι ≫ y = τ ∧
    IsSeparated (p.imageι ≫ y) ∧ QuasiCompact (p.imageι ≫ y) ∧
    LocallyOfFiniteType (p.imageι ≫ y) := by
  have : QuasiCompact (p ≫ y) := hp.symm ▸ (inferInstance : QuasiCompact τ)
  have : QuasiCompact p := QuasiCompact.of_comp p y
  refine ⟨integral_schematic_image p, inferInstance, ?_, inferInstance,
    p.toImage_imageι, ?_, inferInstance, inferInstance, inferInstance⟩
  · exact p.ker.range_subschemeι.trans p.support_ker
  · rw [← Category.assoc, p.toImage_imageι, hp]

end Q473.CountBridge
