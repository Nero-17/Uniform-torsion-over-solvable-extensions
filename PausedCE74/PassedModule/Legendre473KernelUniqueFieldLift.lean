import Legendre473BaseEquiv
import Legendre473KernelFieldProjections

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

theorem kernelUniqueFieldLift473 {L : Type} [Field L] [Algebra ℚ L]
    (f : sumPairRing →ₐ[ℚ] L) (hx : f inversePairDX = 0) (hy : f sumPairDen = 0) :
    ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
        (d = inversePairCubic ∧ z = sumPairDen)) ∧
      ∃! u : Spec (.of L) ⟶ Spec (.of (refinedSecondRing d z)),
        u ≫ (refinedSpecSecond d z ≫ refinedSpecFirst d) =
          Spec.map (CommRingCat.ofHom f.toRingHom) ∧
        u ≫ (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
            Spec.map (CommRingCat.ofHom sumPairLeft.toRingHom) ≫ legendreInl =
          (fieldPoint (some (finiteEquiv L (f.comp sumPairLeft)))).left ∧
        u ≫ (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
            Spec.map (CommRingCat.ofHom sumPairRight.toRingHom) ≫ legendreInl =
          (fieldPoint (some (finiteEquiv L (f.comp sumPairRight)))).left := by
  obtain ⟨d, z, hdz, u, ⟨hbase, hproj⟩, _⟩ := refined_kernel_lift473 f hx hy
  refine ⟨d, z, hdz, u, ⟨hbase, ?_, ?_⟩, ?_⟩
  · have eq := congrArg (fun k => k ≫ legendreInl) (hproj sumPairLeft)
    simp only [Category.assoc] at eq
    refine eq.trans ?_
    change _ = (fieldChart ((finiteEquiv L).symm (finiteEquiv L (f.comp sumPairLeft)))).left
    rw [Equiv.symm_apply_apply]
    rfl
  · have eq := congrArg (fun k => k ≫ legendreInl) (hproj sumPairRight)
    simp only [Category.assoc] at eq
    refine eq.trans ?_
    change _ = (fieldChart ((finiteEquiv L).symm (finiteEquiv L (f.comp sumPairRight)))).left
    rw [Equiv.symm_apply_apply]
    rfl
  · intro v hv
    exact (cancel_mono (refinedSpecSecond d z ≫ refinedSpecFirst d)).mp (hv.1.trans hbase.symm)

end Q473.Legendre473
