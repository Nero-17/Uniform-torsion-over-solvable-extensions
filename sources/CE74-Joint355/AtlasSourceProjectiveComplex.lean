import AtlasSourceProjectiveOpen
import AtlasSourceProjectiveFibre
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000
theorem sourceProjectiveComplex {K : Type} [Field K] [CharZero K]
    (A : GeometricFamily K) (gt : A.FibreAt ℂ) [IsIntegral A.B] [IsIntegral A.X]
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
      ∃ (I : Type) (_ : Fintype I) (g : H.X ⟶ projective I), IsClosedImmersion (prod.lift H.π g) ∧
      ∀ (b : Spec (CommRingCat.of ℂ) ⟶ H.B) (n : ℕ), 0 < n →
        topologicalKrullDim ↥(pullback H.π b) = n →
        ∀ [inst : IsIntegral (pullback H.π b)],
        ∃ D, fixedCanonical (pullback.snd H.π b) D ∧
          ratioDimension (pullback.snd H.π b) D = n := by
  obtain ⟨F,H,u,v,i,j,ou,ov,eq,ev,oi,oj,ei,ej,ne,sur,giT,ft,gi,sm,pr,ij,I,fin,g,cg⟩ :=
    sourceProjectiveOpen A segre spread resolve
  refine ⟨F,H,u,v,i,j,ou,ov,eq,ev,oi,oj,ei,ej,ne,sur,giT,ft,gi,sm,pr,ij,I,fin,g,cg,?_⟩
  intro b n hn dim _
  exact sourceProjectiveFibre A F H gt u v eq i j ei g b n hn dim
#print axioms sourceProjectiveComplex
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags