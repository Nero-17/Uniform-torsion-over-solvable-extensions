import AtlasSourceAffineRefine
import AtlasSourceCompactSpread
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000
theorem sourceCompactFamily {K : Type} [Field K] [CharZero K]
    {B X : Scheme.{0}} [IsIntegral B] [IsIntegral X]
    (t : B ⟶ Spec (CommRingCat.of K)) [Smooth t]
    (π : X ⟶ B) [Smooth π] [GeometricallyIntegral π]
    (spread : ∀ {W Y : Scheme.{0}} [IsIntegral W] (f : Y ⟶ W)
      [LocallyOfFiniteType f] [QuasiCompact f],
      GeometricallyIntegral (pullback.snd f (W.fromSpecStalk (genericPoint W))) →
      ∃ V : W.Opens, genericPoint W ∈ V ∧ ∀ {E : Type} [Field E]
        (b : Spec (CommRingCat.of E) ⟶ W), b (IsLocalRing.closedPoint E) ∈ V →
          IsIntegral (pullback f b))
    (resolve : ∀ {D Z : Scheme.{0}} [IsIntegral Z] (s : Z ⟶ Spec (CommRingCat.of K))
      [IsSeparated s] [QuasiCompact s] [LocallyOfFiniteType s]
      (j : D ⟶ Z) [IsOpenImmersion j] [Smooth (j ≫ s)],
      ∃ (Y : Scheme.{0}) (r : Y ⟶ Z), IsIntegral Y ∧
        (∃ (J : Type) (_ : Fintype J) (h : Y ⟶ projective J),
          IsClosedImmersion (prod.lift r h)) ∧
        Smooth (r ≫ s) ∧ IsIso (pullback.snd r j)) :
    ∃ (W D Z Y : Scheme.{0}) (v : W ⟶ B) (i : D ⟶ X) (d : D ⟶ W)
      (p : Z ⟶ W) (r : Y ⟶ Z) (j : D ⟶ Y) (V : W.Opens),
      IsOpenImmersion v ∧ IsOpenImmersion i ∧ IsOpenImmersion j ∧
      i ≫ π = d ≫ v ∧ j ≫ (r ≫ p) = d ∧ Nonempty V ∧
      Surjective (pullback.snd d V.ι) ∧ Smooth (pullback.snd (r ≫ p) V.ι) ∧
      GeometricallyIntegral (pullback.snd (r ≫ p) V.ι) ∧ IsProper (r ≫ p) ∧
      (∃ (n : ℕ) (h : Z ⟶ projective (Option (Fin n))), IsClosedImmersion (prod.lift p h)) ∧
      ∃ (J : Type) (_ : Fintype J) (h : Y ⟶ projective J),
        IsClosedImmersion (prod.lift r h) := by
  obtain ⟨W,D,v,i,d,aw,nw,ov,ad,oi,sur,sm,gi,e⟩ := sourceAffineRefine π
  have iw : IsIntegral W := isIntegral_of_isOpenImmersion v
  have nd : Nonempty D := d.surjective.nonempty
  have idom : IsIntegral D := isIntegral_of_isOpenImmersion i
  have wl := LocallyOfFiniteType.isLocallyNoetherian (v ≫ t)
  have wn : AlgebraicGeometry.IsNoetherian W := ⟨⟩
  have dl := LocallyOfFiniteType.isLocallyNoetherian d
  have dn : AlgebraicGeometry.IsNoetherian D := ⟨⟩
  obtain ⟨Z,Y,p,r,j,_,_,pr,_,oj,h,⟨V,nV,sd,sy,gy⟩,cl,cr⟩ :=
    sourceCompactSpread (v ≫ t) d spread resolve
  exact ⟨W,D,Z,Y,v,i,d,p,r,j,V,ov,oi,oj,e,h,nV,sd,sy,gy,pr,cl,cr⟩
#print axioms sourceCompactFamily
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
