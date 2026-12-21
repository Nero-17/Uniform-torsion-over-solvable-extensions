import Legendre473BaseEquiv
import Legendre473KernelTwoProjections

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

theorem kernelFieldProjections473 {L : Type} [Field L] [Algebra ℚ L]
    (f : sumPairRing →ₐ[ℚ] L) (hx : f inversePairDX = 0) (hy : f sumPairDen = 0) :
    ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
        (d = inversePairCubic ∧ z = sumPairDen)) ∧
      ∃ u : Spec (.of L) ⟶ Spec (.of (refinedSecondRing d z)),
        u ≫ (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
            Spec.map (CommRingCat.ofHom sumPairLeft.toRingHom) ≫ legendreInl =
          (fieldPoint (some (finiteEquiv L (f.comp sumPairLeft)))).left ∧
        u ≫ (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
            Spec.map (CommRingCat.ofHom sumPairRight.toRingHom) ≫ legendreInl =
          (fieldPoint (some (finiteEquiv L (f.comp sumPairRight)))).left := by
  obtain ⟨d, z, hdz, u, hl, hr⟩ := kernelTwoProjections473 f hx hy
  refine ⟨d, z, hdz, u, ?_, ?_⟩
  · have eq := congrArg (fun k => k ≫ legendreInl) hl
    simp only [Category.assoc] at eq
    refine eq.trans ?_
    change _ = (fieldChart ((finiteEquiv L).symm (finiteEquiv L (f.comp sumPairLeft)))).left
    rw [Equiv.symm_apply_apply]
    rfl
  · have eq := congrArg (fun k => k ≫ legendreInl) hr
    simp only [Category.assoc] at eq
    refine eq.trans ?_
    change _ = (fieldChart ((finiteEquiv L).symm (finiteEquiv L (f.comp sumPairRight)))).left
    rw [Equiv.symm_apply_apply]
    rfl

end Q473.Legendre473
