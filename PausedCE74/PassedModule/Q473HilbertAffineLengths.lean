import Q473HilbertChartRestrict
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_affine_lengths473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (U.f i))
    (irr : ∀ i, IsIrreducible (Set.range (U.f i)))
    (rank : U.I₀ → ℕ)
    (pure : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ i j : U.I₀, genericPoint Y ∈ g '' closure (Set.range (U.f i)) →
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' Set.range (U.f j)) →
      rank i = rank j)
    (affine : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ j : U.I₀,
      ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : IsDomain A) (_ : IsDomain B)
        (_ : Algebra K A) (_ : Algebra K B) (_ : Algebra.FiniteType K A)
        (_ : Algebra.FiniteType K B) (f : A →ₐ[K] B)
        (source : PrimeSpectrum B → X) (target : PrimeSpectrum A → Y),
        Function.Injective source ∧ IsOpenMap target ∧ (∀ t, source t ∈ Set.range (U.f j)) ∧
        (∀ t, g (source t) = target (PrimeSpectrum.comap f.toRingHom t)) ∧
        topologicalKrullDim (closure (Set.range (U.f j))) = ↑(sSup (hilbert473Lengths B)) ∧
        sSup (hilbert473Lengths A) = d ∧ sSup (hilbert473Lengths B) = rank j) :
    IsIntegral X := by
  refine hilbert_joint_chart_restrict473 U p q H u families α field rep valid orbit D ok
    ambient embedded d hn dn models cover irr ?_ ?_
  · intro g hg hp i j hit missing
    have dim (l : U.I₀) :
        topologicalKrullDim (closure (Set.range (U.f l))) = (rank l : WithBot ℕ∞) := by
      obtain ⟨A,B,rA,rB,iA,iB,aA,aB,tA,tB,f,source,target,sinj,op,inside,square,dimB,dimA,len⟩ :=
        affine g hg hp l
      rw [dimB, len]
    rw [dim i, dim j, pure g hg hp i j hit missing]
  · intro g hg hp j
    obtain ⟨A,B,rA,rB,iA,iB,aA,aB,tA,tB,f,source,target,sinj,op,inside,square,dimB,dimA,len⟩ :=
      affine g hg hp j
    exact ⟨A,B,rA,rB,iA,iB,aA,aB,tA,tB,f,source,target,sinj,op,inside,square,dimB,dimA⟩
end Q473Plus.Effect.Payload
