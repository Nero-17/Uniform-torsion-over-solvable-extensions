import Q473Plus.Effect.AffineValue
import Q473Plus.Effect.IntegralChart
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

theorem projective_chart_ext {I Ω : Type} [Fintype I] [Field Ω]
    (y z : Spec (CommRingCat.of Ω) ⟶ projective I) (i : I)
    (hy : ⊤ ≤ y ⁻¹ᵁ coordOpen i) (hz : ⊤ ≤ z ⁻¹ᵁ coordOpen i)
    (h : ∀ j, chartScalar y hy (coordRatio j i) = chartScalar z hz (coordRatio j i)) :
    y = z := by
  let a := (Scheme.ΓSpecIso (.of Ω)).hom
  let B := RingHom.eqLocus (y.appLE _ ⊤ hy ≫ a).hom (z.appLE _ ⊤ hz ≫ a).hom
  have e : y.appLE _ ⊤ hy = z.appLE _ ⊤ hz := by
    apply (cancel_mono a).mp
    apply ConcreteCategory.hom_ext
    exact chart_generated i (RingHom.id _) B h
  let V := isAffineOpen_top (Spec (CommRingCat.of Ω))
  apply (cancel_epi V.fromSpec).mp
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec y (coord_affine i) V hy,
    ← IsAffineOpen.SpecMap_appLE_fromSpec z (coord_affine i) V hz, e]

end Q473Plus.Effect.Payload
