import Q473HilbertJointClosedChartDrop
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_evaluation_drop473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    [Algebra K Y.functionField] (d : ℕ)
    (hn : Algebra.trdeg K Y.functionField = d)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = d)
    (models : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p → ∀ (W : irreducibleComponents X),
      g (genericPoints.ofComponent W).val = genericPoint Y →
      ∃ (B : Scheme.{0}) (_ : IsIntegral B) (i : B ⟶ X)
        (hi : i (genericPoint B) = (genericPoints.ofComponent W).val) (m : ℕ),
        topologicalKrullDim W.val = m ∧
        ∀ h : (i ≫ g) (genericPoint B) = genericPoint Y,
          letI := ((branchGenericMap (i ≫ g) h).comp
            (algebraMap K Y.functionField)).toAlgebra
          Algebra.trdeg K B.functionField = m)
    (chart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U)
    (branchLower : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ W : irreducibleComponents X, g (genericPoints.ofComponent W).val = genericPoint Y →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim W.val ≤ topologicalKrullDim C.val)
    (affine :
      ∀ C : irreducibleComponents X,
      ∃ (k : U.I₀) (L : Type) (_ : Field L) (_ : Algebra K L) (x : Fin D.1 → L)
        (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra K B)
        (_ : Algebra.FiniteType K B) (f : (MvPolynomial (Fin D.1) K ⧸ RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom) →ₐ[K] B)
        (localSource : Spec (.of B) ⟶ U.X k) (target : Spec (.of (MvPolynomial (Fin D.1) K ⧸ RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom)) ⟶ Y)
        (_ : IsOpenImmersion target)
        (inc : Set.range ⇑(localSource ≫ H.maps U p families k) ⊆ Set.range ⇑target),

        Function.Injective (fun t => U.f k (localSource t)) ∧ (∀ t, U.f k (localSource t) ∈ C.val) ∧
        IsOpenImmersion.lift target (localSource ≫ H.maps U p families k) inc =
          Spec.map (CommRingCat.ofHom f.toRingHom) ∧
        topologicalKrullDim C.val ≤ ↑(sSup (hilbert473Lengths B)) ∧
        sSup (hilbert473Lengths (MvPolynomial (Fin D.1) K ⧸ RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom)) ≤ d) :
    IsIntegral X := by
  refine hilbert_joint_closed_chart_drop473 U p q H u families α field rep
    valid orbit D ok ambient embedded d hn dn models chart branchLower ?_
  intro C
  obtain ⟨k,L,rL,aL,x,B,rB,iB,aB,tB,f,localSource,target,openTarget,
    inc,sinj,inside,liftEq,dimB,dimA⟩ := affine C
  have prime : (RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom).IsPrime := by
    exact (inferInstance : (⊥ : Ideal L).IsPrime).comap (MvPolynomial.aeval (R := K) x).toRingHom
  exact ⟨k, D.1, RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom, prime,
    B, rB, iB, aB, tB, f, localSource, target, openTarget, inc,
    sinj, inside, liftEq, dimB, dimA⟩
end Q473Plus.Effect.Payload
