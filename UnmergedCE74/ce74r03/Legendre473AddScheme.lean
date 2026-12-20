import Legendre473AddOverlap
import Legendre473GlueScheme

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] [Algebra ℚ R]

private theorem overlapMap_chart_apply (b : Bool) (z : Chart (!b)) :
    overlapMap b (algebraMap (Chart (!b)) (Overlap (!b)) z) = chartTransition b z := by
  rw [overlapMap, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

theorem chart_overlap_morphism (f : Chart false →ₐ[ℚ] R) (g : Chart true →ₐ[ℚ] R)
    (h : ∃ l : Overlap false →ₐ[ℚ] R,
      (∀ z, l (algebraMap (Chart false) (Overlap false) z) = f z) ∧
      l.comp (chartTransition false) = g) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ legendreInl =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ legendreInr := by
  obtain ⟨l, hl, rfl⟩ := h
  let p := Spec.map (CommRingCat.ofHom l.toRingHom)
  have hleft : p ≫ glueLeft = Spec.map (CommRingCat.ofHom f.toRingHom) := by
    rw [glueLeft, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext hl
  have hright : p ≫ glueRight =
      Spec.map (CommRingCat.ofHom (l.comp (chartTransition false)).toRingHom) := by
    rw [glueRight, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change l (overlapMap false (algebraMap (Chart true) (Overlap true) z)) =
      l (chartTransition false z)
    exact congrArg l (overlapMap_chart_apply false z)
  rw [← hleft, ← hright, Category.assoc, Category.assoc, legendre_glue]

end Q473.Legendre473
