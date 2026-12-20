import AtlasHitAffine
import Q473Plus.Effect.PowerSeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4500
variable {K : Type} [Field K]
theorem sourceIrreducible (a : Ranked K) (n : ℕ) (L : Type) [Field L] [Algebra K L]
    [GeometricallyIrreducible a.family.t] [GeometricallyIntegral a.family.π] [Smooth a.family.π] :
    IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
  induction n with
  | zero =>
    change IrreducibleSpace ↥(pullback (𝟙 a.family.B ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    rw [Category.id_comp]
    exact GeometricallyIrreducible.irreducibleSpace_of_subsingleton
      (f := pullback.snd a.family.t (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  | succ n ih =>
    have gi : GeometricallyIntegral (a.family.powers.p n) := by
      change GeometricallyIntegral (pullback.fst (a.family.stage n).2 a.family.π)
      infer_instance
    rw [← a.family.powers.comp, Category.assoc]
    rw [← (pullbackRightPullbackFstIso (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) (a.family.powers.p n)).hom.homeomorph.irreducibleSpace_iff]
    infer_instance
#print axioms sourceIrreducible
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
