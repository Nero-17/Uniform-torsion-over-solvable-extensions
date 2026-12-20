import AtlasSourceJointSpread
import AtlasSourceGenericPoint
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000

theorem sourceCompactSpread {K : Type} [Field K] [CharZero K]
    {B U : Scheme.{0}} [IsIntegral U] [IsIntegral B] [AlgebraicGeometry.IsNoetherian B] [IsAffine U] [IsAffine B] [AlgebraicGeometry.IsNoetherian U] (t : B ⟶ Spec (CommRingCat.of K))
    [IsSeparated t] [QuasiCompact t] [Smooth t]
    (d : U ⟶ B) [Smooth d] [GeometricallyIntegral d] [IsDominant d]
    (spread : ∀ {Y : Scheme.{0}} (f : Y ⟶ B) [LocallyOfFiniteType f] [QuasiCompact f],
      GeometricallyIntegral (pullback.snd f (B.fromSpecStalk (genericPoint B))) →
      ∃ W : B.Opens, genericPoint B ∈ W ∧ ∀ {E : Type} [Field E]
        (b : Spec (CommRingCat.of E) ⟶ B), b (IsLocalRing.closedPoint E) ∈ W →
          IsIntegral (pullback f b))
    (resolve : ∀ {X : Scheme.{0}} [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of K))
      [IsSeparated s] [QuasiCompact s] [LocallyOfFiniteType s]
      (j : U ⟶ X) [IsOpenImmersion j] [Smooth (j ≫ s)],
      ∃ (Y : Scheme.{0}) (r : Y ⟶ X), IsIntegral Y ∧
        (∃ (J : Type) (_ : Fintype J) (h : Y ⟶ projective J),
          IsClosedImmersion (prod.lift r h)) ∧
        Smooth (r ≫ s) ∧ IsIso (pullback.snd r j)) :
    ∃ (X Y : Scheme.{0}) (p : X ⟶ B) (r : Y ⟶ X) (i : U ⟶ Y),
      IsIntegral X ∧ IsIntegral Y ∧ IsProper (r ≫ p) ∧
      Smooth ((r ≫ p) ≫ t) ∧ IsOpenImmersion i ∧ i ≫ (r ≫ p) = d ∧
      (∃ V : B.Opens, Nonempty V ∧ Surjective (pullback.snd d V.ι) ∧
        Smooth (pullback.snd (r ≫ p) V.ι) ∧ GeometricallyIntegral (pullback.snd (r ≫ p) V.ι)) ∧
      (∃ (n : ℕ) (h : X ⟶ projective (Option (Fin n))), IsClosedImmersion (prod.lift p h)) ∧
      ∃ (J : Type) (_ : Fintype J) (h : Y ⟶ projective J),
        IsClosedImmersion (prod.lift r h) := by
  obtain ⟨X,Y,p,r,i,ix,iy,pr,sm,oi,e,gi,cl,rr⟩ := sourceGenericCompactification t d resolve
  exact ⟨X,Y,p,r,i,ix,iy,pr,sm,oi,e,sourceJointSpread (r ≫ p) t d gi spread,cl,rr⟩
#print axioms sourceCompactSpread
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags