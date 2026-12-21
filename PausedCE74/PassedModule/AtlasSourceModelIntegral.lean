import AtlasHitAffine
import Q473Plus.Effect.PowerSeed
import Q473Plus.Effect.BaseChangeSeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000
variable {K : Type} [Field K]

theorem sourceModelIntegral (M : GeometricFamily K) (n : ℕ) (L : Type) [Field L] [Algebra K L]
    [GeometricallyIntegral M.t] [LocallyOfFiniteType M.t]
    [GeometricallyIntegral M.π] [Smooth M.π] :
    IsIntegral (pullback (M.powers.q n ≫ M.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
  induction n with
  | zero =>
    change IsIntegral (pullback (𝟙 M.B ≫ M.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    rw [Category.id_comp]
    exact GeometricallyIntegral.isIntegral_of_subsingleton
      (f := pullback.snd M.t (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  | succ n ih =>
    have gi : GeometricallyIntegral (M.powers.p n) := by
      change GeometricallyIntegral (pullback.fst (M.stage n).2 M.π)
      infer_instance
    have lf := powerLocallyFinite M n
    have noeth := LocallyOfFiniteType.isLocallyNoetherian
      (pullback.snd (M.powers.q n ≫ M.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    rw [← M.powers.comp, Category.assoc]
    exact IsIntegral.of_isIso (pullbackRightPullbackFstIso (M.powers.q n ≫ M.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) (M.powers.p n)).hom

#print axioms sourceModelIntegral
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
