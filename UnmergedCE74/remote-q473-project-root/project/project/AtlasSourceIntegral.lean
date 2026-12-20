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

theorem sourceIntegral (a : Ranked K) (n : ℕ) (L : Type) [Field L] [Algebra K L]
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π] :
    IsIntegral (pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
  induction n with
  | zero =>
    change IsIntegral (pullback (𝟙 a.family.B ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    rw [Category.id_comp]
    exact GeometricallyIntegral.isIntegral_of_subsingleton
      (f := pullback.snd a.family.t (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  | succ n ih =>
    have gi : GeometricallyIntegral (a.family.powers.p n) := by
      change GeometricallyIntegral (pullback.fst (a.family.stage n).2 a.family.π)
      infer_instance
    have lf := powerLocallyFinite a.family n
    have noeth := LocallyOfFiniteType.isLocallyNoetherian
      (pullback.snd (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    rw [← a.family.powers.comp, Category.assoc]
    exact IsIntegral.of_isIso (pullbackRightPullbackFstIso (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) (a.family.powers.p n)).hom

theorem sourceTensorDomain {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (L : Type) [Field L] [Algebra K L]
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π] :
    IsDomain (C.R ⊗[K] L) := by
  have := sourceIntegral a n L
  obtain ⟨c,oc,_,_⟩ := base_change_seed C base (Spec.map (CommRingCat.ofHom (algebraMap K L))) rfl
  exact (affine_isIntegral_iff (CommRingCat.of (C.R ⊗[K] L))).mp (isIntegral_of_isOpenImmersion c)
#print axioms sourceTensorDomain
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
