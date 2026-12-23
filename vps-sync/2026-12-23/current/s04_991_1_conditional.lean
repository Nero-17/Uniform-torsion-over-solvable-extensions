import AtlasSourceProjectiveOpen
import AtlasSourceProjectiveFibre

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 5500

theorem ce74_projective_dense_fibres {K : Type} [Field K] [CharZero K]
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
      IsOpenImmersion i ∧ IsIso j ∧ i ≫ H.π = F.π ≫ j ∧ j ≫ H.t = F.t ∧
      Nonempty F.X ∧ Surjective F.π ∧ GeometricallyIntegral H.t ∧ LocallyOfFiniteType H.t ∧
      GeometricallyIntegral H.π ∧ Smooth H.π ∧ IsProper H.π ∧
      ∃ (I : Type) (_ : Fintype I) (g : H.X ⟶ projective I),
      IsClosedImmersion (prod.lift H.π g) ∧
      ∀ {E : Type} [Field E] (b : Spec (CommRingCat.of E) ⟶ H.B),
        IsOpenImmersion (pullback.snd i (pullback.fst H.π b)) ∧
        IsDominant (pullback.snd i (pullback.fst H.π b)) ∧
        ∀ (_ : A.FibreAt E) (n : ℕ), 0 < n → topologicalKrullDim ↥(pullback H.π b) = n →
        ∃ _h : IsIntegral (pullback H.π b),
          ∃ D, fixedCanonical (pullback.snd H.π b) D ∧
            ratioDimension (pullback.snd H.π b) D = n := by
  obtain ⟨F,H,u,v,i,j,ou,ov,eq,vt,oi,oj,ei,jt,nF,sF,gt,lt,gh,sh,pr,ij,I,fi,g,cg⟩ :=
    sourceProjectiveOpen A segre spread resolve
  refine ⟨F,H,u,v,i,j,ou,ov,eq,vt,oi,ij,ei,jt,nF,sF,gt,lt,gh,sh,pr,I,fi,g,cg,?_⟩
  intro E _ b
  have intH : IsIntegral (pullback H.π b) :=
    GeometricallyIntegral.geometrically_isIntegral (f := H.π) _ _ _ (.of_hasPullback _ _)
  let a := pullback.fst H.π b
  let l := pullback.snd i a
  have s : Surjective (i ≫ H.π) := by rw [ei]; infer_instance
  have sl : Surjective (l ≫ pullback.snd H.π b) :=
    MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback i a).paste_vert (IsPullback.of_hasPullback H.π b)) s
  have ne : Nonempty ↥(pullback i a) := (l ≫ pullback.snd H.π b).surjective.nonempty
  have ol : IsOpenImmersion l := by unfold l a; infer_instance
  refine ⟨ol, ⟨l.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩, ?_⟩
  intro promise n hn dim
  exact ⟨intH, sourceProjectiveFibre A F H promise u v eq i j ei g b n hn dim⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
