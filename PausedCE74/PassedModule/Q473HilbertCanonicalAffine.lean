import Q473HilbertCanonicalBranch
import Q473HilbertOpenDimension
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Scheme.IdealSheafData Topology
set_option backward.isDefEq.respectTransparency false

theorem hilbert_canonical_affine473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
    (affineFormula : ∀ (S : Closeds X) [IsIntegral (vanishingIdeal S).subscheme]
      (g : X ⟶ Y), g ≫ q = p →
      ∀ h : ((vanishingIdeal S).subschemeι ≫ g)
          (genericPoint (vanishingIdeal S).subscheme) = genericPoint Y,
      letI := ((branchGenericMap ((vanishingIdeal S).subschemeι ≫ g) h).comp
          (algebraMap K Y.functionField)).toAlgebra
      ∃ (A : Scheme.{0}) (_ : IsIntegral A) (_ : IsAffine A)
        (i : A ⟶ (vanishingIdeal S).subscheme) (_ : IsOpenImmersion i)
        (hit : i (genericPoint A) = genericPoint (vanishingIdeal S).subscheme) (m : ℕ),
        topologicalKrullDim (vanishingIdeal S).subscheme ≤ topologicalKrullDim A ∧
        topologicalKrullDim A = m ∧
        letI := ((branchGenericMap i hit).comp
          (algebraMap K (vanishingIdeal S).subscheme.functionField)).toAlgebra
        Algebra.trdeg K A.functionField = m)
    (chart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U)
    (branchLower : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ W : irreducibleComponents X, g (genericPoints.ofComponent W).val = genericPoint Y →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim W.val ≤ topologicalKrullDim C.val)
    (drop : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim C.val < topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    IsIntegral X := by
  refine hilbert_canonical_branch473 U p q H u families α field rep valid orbit D ok ambient
    embedded d hn dn ?_ chart branchLower drop
  intro S hS g hp h
  letI := ((branchGenericMap ((vanishingIdeal S).subschemeι ≫ g) h).comp
    (algebraMap K Y.functionField)).toAlgebra
  obtain ⟨A,hA,_,i,hi,hit,m,full,dim,localDim⟩ := affineFormula S g hp h
  letI : IsIntegral A := hA
  letI : IsOpenImmersion i := hi
  exact ⟨m,hilbert_open_dimension473 i hit K m full dim localDim⟩
end Q473Plus.Effect.Payload
