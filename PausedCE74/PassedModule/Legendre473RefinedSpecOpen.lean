import Legendre473RefinedDecodeUnits

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

def refinedSpecFirst (d : sumPairRing) :=
  Spec.map (CommRingCat.ofHom (algebraMap sumPairRing (refinedFirstRing d)))

def refinedSpecSecond (d z : sumPairRing) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (refinedFirstRing d) (refinedSecondRing d z)))

instance refinedSpecFirstOpen (d : sumPairRing) :
    IsOpenImmersion (refinedSpecFirst d) := by
  unfold refinedSpecFirst
  infer_instance

instance refinedSpecSecondOpen (d z : sumPairRing) :
    IsOpenImmersion (refinedSpecSecond d z) := by
  unfold refinedSpecSecond
  infer_instance

theorem refinedSpecComposite (d z : sumPairRing) :
    refinedSpecSecond d z ≫ refinedSpecFirst d =
      Spec.map (CommRingCat.ofHom
        ((refinedSecondMap d z).comp (refinedFirstMap d)).toRingHom) := by
  unfold refinedSpecSecond refinedSpecFirst
  rw [← Spec.map_comp]
  rfl

theorem refinedSpecCompositeOpen (d z : sumPairRing) :
    IsOpenImmersion (Spec.map
      (show CommRingCat.of sumPairRing ⟶ CommRingCat.of (refinedSecondRing d z) from
        CommRingCat.ofHom ((refinedSecondMap d z).comp (refinedFirstMap d)).toRingHom)) := by
  rw [← refinedSpecComposite d z]
  infer_instance

theorem refinedSpecActualBranches :
    IsOpenImmersion (refinedSpecSecond inversePairDelta inversePairDX ≫
      refinedSpecFirst inversePairDelta) ∧
    IsOpenImmersion (refinedSpecSecond inversePairCubic sumPairDen ≫
      refinedSpecFirst inversePairCubic) :=
  ⟨inferInstance, inferInstance⟩

end Q473.Legendre473
