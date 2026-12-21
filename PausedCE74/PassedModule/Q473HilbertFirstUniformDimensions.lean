import Q473HilbertOpenCoverSup
import Q473HilbertChartDimension
import Q473Plus.Effect.ClosedSupport
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Scheme.IdealSheafData Topology
theorem hilbert_first_uniform_dimensions1113 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (codes : ℕ → PresentationCode K n) (D : PresentationCode K n)
    (j : ℕ) (hj : codes j = D)
    (semantic : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D)
      (Empty.elim : Empty → ℂ))
    (ambient : ℕ)
    (charts : ∀ i ≤ j, Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (codes i) = true →
      (∀ t < i, Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (codes t) ≠ true) →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit (codes i)))
    [Algebra K Y.functionField] (d : ℕ)
    (hn : Algebra.trdeg K Y.functionField = d)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = d)
    (affineFormula : ∀ (S : Closeds X) [IsIntegral (vanishingIdeal S).subscheme]
      (g : X ⟶ Y), g ≫ q = p →
      ∀ h : ((vanishingIdeal S).subschemeι ≫ g)
          (genericPoint (vanishingIdeal S).subscheme) = genericPoint Y,
      letI := ((branchGenericMap ((vanishingIdeal S).subschemeι ≫ g) h).comp
          (algebraMap K Y.functionField)).toAlgebra
      ∀ x : (vanishingIdeal S).subscheme, ∃ (A : Scheme.{0}) (_ : IsIntegral A) (_ : IsAffine A)
        (i : A ⟶ (vanishingIdeal S).subscheme) (_ : IsOpenImmersion i)
        (hit : i (genericPoint A) = genericPoint (vanishingIdeal S).subscheme) (m : ℕ),
        x ∈ Set.range i ∧
        topologicalKrullDim A = m ∧
        letI := ((branchGenericMap i hit).comp
          (algebraMap K (vanishingIdeal S).subscheme.functionField)).toAlgebra
        Algebra.trdeg K A.functionField = m)
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (U.f i))
    (irr : ∀ i, IsIrreducible (Set.range (U.f i)))
    (V : ∀ i, Set (closure (Set.range (U.f i))) → Prop)
    (op : ∀ i t, V i t → IsOpen t)
    (covers : ∀ i x, ∃ t, V i t ∧ x ∈ t)
    (rank : ℕ)
    (dim : ∀ i t, V i t → topologicalKrullDim t = rank)
    (drop : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim C.val < topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    ∃ i ≤ j, scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit codes (j+1) = Option.some i ∧
      (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (codes i))
          (Empty.elim : Empty → L)) ∧
      ∃! g : X ⟶ Y, (∀ t, U.f t ≫ g = H.maps U p families t) ∧ g ≫ q = p ∧ IsIso g := by
  have models : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p → ∀ (W : irreducibleComponents X),
      g (genericPoints.ofComponent W).val = genericPoint Y →
      ∃ (B : Scheme.{0}) (_ : IsIntegral B) (i : B ⟶ X)
        (hi : i (genericPoint B) = (genericPoints.ofComponent W).val) (m : ℕ),
        topologicalKrullDim W.val = m ∧
        ∀ h : (i ≫ g) (genericPoint B) = genericPoint Y,
          letI := ((branchGenericMap (i ≫ g) h).comp
            (algebraMap K Y.functionField)).toAlgebra
          Algebra.trdeg K B.functionField = m := by
    intro g hg hp W hit
    let S : Closeds X := ⟨W.val, isClosed_of_mem_irreducibleComponents W.val W.property⟩
    let j := (vanishingIdeal S).subschemeι
    have image : Set.range j = W.val := by
      unfold j
      rw [range_subschemeι, coe_support_vanishingIdeal] <;> rfl
    have irr : IsIrreducible (Set.range j) := by
      rw [image]
      exact W.property.1
    haveI : IrreducibleSpace (vanishingIdeal S).subscheme :=
      j.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
        (isIrreducible_iff_irreducibleSpace.mp irr)
    haveI := vanishingSubscheme_reduced S
    haveI : IsIntegral (vanishingIdeal S).subscheme :=
      isIntegral_of_irreducibleSpace_of_isReduced _
    have mem : (genericPoints.ofComponent W).val ∈ Set.range j := by
      rw [image]
      exact (genericPoints.isGenericPoint_ofComponent W).mem
    obtain ⟨x,hx⟩ := mem
    have hi : j (genericPoint (vanishingIdeal S).subscheme) = (genericPoints.ofComponent W).val := by
      have hs := (genericPoint_specializes x).map j.continuous
      rw [hx] at hs
      refine (hs.antisymm ?_).eq
      apply (genericPoints.isGenericPoint_ofComponent W).specializes
      rw [← image]
      exact Set.mem_range_self _
    have h : (j ≫ g) (genericPoint (vanishingIdeal S).subscheme) = genericPoint Y :=
      (congrArg g hi).trans hit
    letI := ((branchGenericMap (j ≫ g) h).comp (algebraMap K Y.functionField)).toAlgebra
    obtain ⟨m,dm,hm⟩ := hilbert_chart_dimension473 K (affineFormula S g hp h)
    have eq := IsHomeomorph.topologicalKrullDim_eq _ j.isEmbedding.toHomeomorph.isHomeomorph
    rw [image] at eq
    exact ⟨_, inferInstanceAs (IsIntegral (vanishingIdeal S).subscheme), j, hi, m,
      eq.symm.trans dm, fun _ => hm⟩
  
  have chartDim (i : U.I₀) : topologicalKrullDim (closure (Set.range (U.f i))) = rank := by
    let W : {t // V i t} → Set (closure (Set.range (U.f i))) := fun t => t.val
    have cov : ∀ x, ∃ t, x ∈ W t := by
      intro x
      obtain ⟨t,ht,hx⟩ := covers i x
      exact ⟨⟨t,ht⟩,hx⟩
    rw [hilbert_open_cover_sup473 W (fun t => op i t.val t.property) cov]
    refine le_antisymm (iSup_le fun t => (dim i t.val t.property).le) ?_
    obtain ⟨x,hx⟩ := (irr i).nonempty
    obtain ⟨t,_⟩ := cov ⟨x,subset_closure hx⟩
    exact (dim i t.val t.property).ge.trans (le_iSup (fun t => topologicalKrullDim (W t)) t)
  exact hilbert_first_chart_dimensions1113 U p q refs H u families α field rep valid orbit
    codes D j hj semantic ambient charts d hn dn models cover irr
    (fun i l => (chartDim i).trans (chartDim l).symm) drop
end Q473Plus.Effect.Payload
