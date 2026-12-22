import Q473Plus.Effect.FieldSearch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
theorem seedDominantTransfer {S T U W Y X : Scheme.{0}} (f : W ⟶ S)
    {l : T ⟶ S} {m : U ⟶ S} (u : U ≅ T) (v : pullback f m ≅ pullback f l)
    (hv : v.hom ≫ pullback.snd _ _ = pullback.snd _ _ ≫ u.hom)
    (π : X ⟶ U) (j : Y ⟶ pullback f m) (p : Y ⟶ X)
    [IsOpenImmersion j] [IsDominant p]
    (h : p ≫ π = j ≫ pullback.snd _ _) :
    ∃ j' : Y ⟶ pullback f l, IsOpenImmersion j' ∧ IsDominant p ∧
      p ≫ (π ≫ u.hom) = j' ≫ pullback.snd _ _ := by
  refine ⟨j ≫ v.hom, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc j, hv, ← Category.assoc p, h, Category.assoc]
#print axioms seedDominantTransfer
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
