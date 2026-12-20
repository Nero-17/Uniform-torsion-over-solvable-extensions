import Legendre473ProperMap
import Legendre473GlueScheme

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

set_option backward.isDefEq.respectTransparency false

variable {P : Scheme.{0}} (i : Bool → (Spec (CommRingCat.of ℚ[X]) ⟶ P))
    (compat : glueLeft ≫ chartProjection false ≫ i false =
      glueRight ≫ chartProjection true ≫ i true)

def legendreProjection : legendreScheme ⟶ P :=
  pushout.desc (chartProjection false ≫ i false) (chartProjection true ≫ i true) compat

@[reassoc (attr := simp)]
theorem legendreInl_projection :
    legendreInl ≫ legendreProjection i compat = chartProjection false ≫ i false :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem legendreInr_projection :
    legendreInr ≫ legendreProjection i compat = chartProjection true ≫ i true :=
  pushout.inr_desc _ _ _

theorem chartProjection_toBase (b : Bool) :
    chartProjection b ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b))) := by
  rw [chartProjection, ← Spec.map_comp]
  apply congrArg Spec.map
  ext r
  exact (aeval (x b) : ℚ[X] →ₐ[ℚ] Chart b).commutes r

theorem legendreProjection_toBase (q : P ⟶ Spec (CommRingCat.of ℚ))
    (base : ∀ b, i b ≫ q = Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))) :
    legendreProjection i compat ≫ q = legendreToBase := by
  apply pushout.hom_ext
  · change legendreInl ≫ _ = legendreInl ≫ _
    rw [legendreInl_projection_assoc, base, chartProjection_toBase, legendreInl_toBase]
  · change legendreInr ≫ _ = legendreInr ≫ _
    rw [legendreInr_projection_assoc, base, chartProjection_toBase, legendreInr_toBase]

end Q473.Legendre473
