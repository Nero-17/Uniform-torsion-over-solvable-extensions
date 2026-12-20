import AtlasSourceAffineCompactification
import AtlasSourceGenericPoint
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000

theorem sourceGenericCompactification {K : Type} [Field K] [CharZero K]
    {B U : Scheme.{0}} [IsIntegral U] [IsIntegral B] [IsAffine U] [IsAffine B] [AlgebraicGeometry.IsNoetherian U] (t : B ⟶ Spec (CommRingCat.of K))
    [IsSeparated t] [QuasiCompact t] [Smooth t]
    (d : U ⟶ B) [Smooth d] [GeometricallyIntegral d]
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
      GeometricallyIntegral (pullback.snd (r ≫ p) (B.fromSpecStalk (genericPoint B))) ∧
      (∃ (n : ℕ) (h : X ⟶ projective (Option (Fin n))), IsClosedImmersion (prod.lift p h)) ∧
      ∃ (J : Type) (_ : Fintype J) (h : Y ⟶ projective J),
        IsClosedImmersion (prod.lift r h) := by
  obtain ⟨X,Y,p,r,i,ix,iy,pr,sm,oi,e,cl,rr⟩ := sourceAffineCompactification t d resolve
  have dom : IsDominant i := ⟨i.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have gi : GeometricallyIntegral (i ≫ r ≫ p) := by rw [e]; infer_instance
  exact ⟨X,Y,p,r,i,ix,iy,pr,sm,oi,e,sourceGenericPoint i (r ≫ p),cl,rr⟩
#print axioms sourceGenericCompactification
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags