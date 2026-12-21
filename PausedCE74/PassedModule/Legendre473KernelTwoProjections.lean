import Legendre473RefinedKernelLift

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

theorem kernelTwoProjections473 {L : Type} [Field L] [Algebra ℚ L]
    (f : sumPairRing →ₐ[ℚ] L) (hx : f inversePairDX = 0) (hy : f sumPairDen = 0) :
    ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
        (d = inversePairCubic ∧ z = sumPairDen)) ∧
      ∃ u : Spec (.of L) ⟶ Spec (.of (refinedSecondRing d z)),
        u ≫ (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
            Spec.map (CommRingCat.ofHom sumPairLeft.toRingHom) =
          Spec.map (CommRingCat.ofHom (f.comp sumPairLeft).toRingHom) ∧
        u ≫ (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
            Spec.map (CommRingCat.ofHom sumPairRight.toRingHom) =
          Spec.map (CommRingCat.ofHom (f.comp sumPairRight).toRingHom) := by
  obtain ⟨d, z, hdz, u, ⟨_, h⟩, _⟩ := refined_kernel_lift473 f hx hy
  exact ⟨d, z, hdz, u, h sumPairLeft, h sumPairRight⟩

end Q473.Legendre473
