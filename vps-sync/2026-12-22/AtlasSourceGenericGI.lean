import Q473Plus.Effect.DenseGI
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 3000000
theorem sourceGenericGI {U Y B : Scheme.{0}} [IsIntegral Y]
    (i : U ⟶ Y) [IsDominant i] [QuasiCompact i]
    (p : Y ⟶ B) [GeometricallyIntegral (i ≫ p)]
    {K : Type} [Field K] (b : Spec (CommRingCat.of K) ⟶ B) [Flat b] :
    GeometricallyIntegral (pullback.snd p b) := by
  let a := pullback.fst p b
  let j := pullback.snd i a
  have sd : IsSchemeTheoreticallyDominant i := IsSchemeTheoreticallyDominant.of_isDominant i
  have sdj : IsSchemeTheoreticallyDominant j := by unfold j a; infer_instance
  have hj : IsDominant j := inferInstance
  have gj : GeometricallyIntegral (j ≫ pullback.snd p b) :=
    MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback i a).paste_vert (IsPullback.of_hasPullback p b))
      (show GeometricallyIntegral (i ≫ p) from inferInstance)
  have intj : IsIntegral (pullback i a) :=
    GeometricallyIntegral.geometrically_isIntegral b _ _
      ((IsPullback.of_hasPullback i a).paste_vert (IsPullback.of_hasPullback p b))
  have red := IsSchemeTheoreticallyDominant.isReduced j
  exact Q473Plus.Dominance.geometricallyIntegral_of_dense j _
#print axioms sourceGenericGI
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
