import Legendre473GlueScheme
import Legendre473Smooth

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

theorem chart_spec_smooth (b : Bool) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr (chart_smooth b)

set_option backward.isDefEq.respectTransparency false in
theorem legendreToBase_smooth : Smooth legendreToBase := by
  haveI : HasRingHomProperty (@AlgebraicGeometry.Smooth.{0}) RingHom.Smooth := inferInstance
  apply IsZariskiLocalAtSource.of_openCover (P := @AlgebraicGeometry.Smooth.{0}) legendreCover
  intro b
  change Bool at b
  change Smooth (legendreIn b ≫ legendreToBase)
  rw [legendreIn_toBase]
  exact chart_spec_smooth b

end Q473.Legendre473
