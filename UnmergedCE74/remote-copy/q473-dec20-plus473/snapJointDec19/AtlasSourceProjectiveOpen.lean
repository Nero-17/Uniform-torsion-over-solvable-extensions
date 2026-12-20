import AtlasSourceCompactFamily
import AtlasSourceSegreBase
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000
theorem sourceProjectiveOpen {K : Type} [Field K] [CharZero K]
    (A : GeometricFamily K) [IsIntegral A.B] [IsIntegral A.X]
    [Smooth A.t] [GeometricallyIntegral A.t] [Smooth A.π] [GeometricallyIntegral A.π]
    (segre : ∀ (I J : Type) [Fintype I] [Fintype J], ∃ s : projective I ⨯ projective J ⟶ projective (I × J), IsClosedImmersion s)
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
    ∃ (F H : GeometricFamily K) (u : F.X ⟶ A.X) (v : F.B ⟶ A.B)
      (i : F.X ⟶ H.X) (j : F.B ⟶ H.B),
      IsOpenImmersion u ∧ IsOpenImmersion v ∧ u ≫ A.π = F.π ≫ v ∧ v ≫ A.t = F.t ∧
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ i ≫ H.π = F.π ≫ j ∧ j ≫ H.t = F.t ∧
      Nonempty F.X ∧ Surjective F.π ∧ GeometricallyIntegral H.t ∧ LocallyOfFiniteType H.t ∧
      GeometricallyIntegral H.π ∧ Smooth H.π ∧ IsProper H.π ∧ IsIso j ∧
      ∃ (I : Type) (_ : Fintype I) (g : H.X ⟶ projective I), IsClosedImmersion (prod.lift H.π g) := by
  obtain ⟨W,D,Z,Y,v,i,d,p,r,j,V,ov,oi,oj,e,h,nV,sd,sy,gy,pr,⟨n,g,cg⟩,⟨J,fn,hg,ch⟩⟩ :=
    sourceCompactFamily A.t A.π spread resolve
  obtain ⟨m,cm⟩ := sourceTwoStageBase p r g hg V.ι (segre _ _)
  obtain ⟨l,k,ol,ok,el,ek⟩ := sourceShrinkPair d (r ≫ p) d (𝟙 D) j (Category.id_comp _) h V
  let F := sourceRestriction d (v ≫ A.t) V
  let H := sourceRestriction (r ≫ p) (v ≫ A.t) V
  have nonemptyD : Nonempty ↥(pullback d V.ι) := (pullback.snd d V.ι).surjective.nonempty
  have git := sourceShrinkIntegral A.t (V.ι ≫ v)
  rw [Category.assoc] at git
  refine ⟨F,H,?_⟩
  dsimp only [F,H,sourceRestriction]
  refine ⟨l ≫ i,V.ι ≫ v,k,𝟙 V.toScheme,inferInstance,inferInstance,?_,?_,ok,
    inferInstance,?_,?_,nonemptyD,sd,git,?_,gy,sy,?_,inferInstance,Option (Fin n) × J,inferInstance,m,cm⟩
  · rw [Category.assoc,e,← Category.assoc,el,Category.assoc]
  · exact Category.assoc _ _ _
  · rw [Category.comp_id]; exact ek
  · exact Category.id_comp _
  · change LocallyOfFiniteType (V.ι ≫ v ≫ A.t)
    infer_instance
  · change IsProper (pullback.snd (r ≫ p) V.ι)
    infer_instance
#print axioms sourceProjectiveOpen
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags