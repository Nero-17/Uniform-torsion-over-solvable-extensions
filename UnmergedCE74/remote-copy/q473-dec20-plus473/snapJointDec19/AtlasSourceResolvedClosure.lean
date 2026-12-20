import AtlasSourceClosure
import AtlasSourceRelativeProper
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000

theorem sourceResolvedClosure {K : Type} [Field K] [CharZero K]
    {B U : Scheme.{0}} [IsIntegral U] (t : B ⟶ Spec (CommRingCat.of K))
    [IsSeparated t] [QuasiCompact t] [Smooth t]
    (d : U ⟶ B) [Smooth d]
    {I : Type} [Fintype I] (g : U ⟶ projective I)
    [IsImmersion (prod.lift d g)] [QuasiCompact (prod.lift d g)]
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
      (∃ h : X ⟶ projective I, IsClosedImmersion (prod.lift p h)) ∧
      ∃ (J : Type) (_ : Fintype J) (h : Y ⟶ projective J),
        IsClosedImmersion (prod.lift r h) := by
  obtain ⟨X,p,G,j,intX,oj,_,e,_,cl⟩ := sourceClosure d g
  have pr := sourceRelativeProper p G
  have sm : Smooth (j ≫ p ≫ t) := by rw [← Category.assoc,e]; infer_instance
  obtain ⟨Y,r,intY,⟨J,fin,H,cH⟩,sy,iso⟩ := resolve (p ≫ t) j
  have rr := sourceRelativeProper r H
  obtain ⟨i,oi,ei⟩ := sourceResolveOpen p d j e r
  exact ⟨X,Y,p,r,i,intX,intY,inferInstance,by rw [Category.assoc]; exact sy,oi,ei,
    ⟨G,cl⟩,J,fin,H,cH⟩
#print axioms sourceResolvedClosure
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
