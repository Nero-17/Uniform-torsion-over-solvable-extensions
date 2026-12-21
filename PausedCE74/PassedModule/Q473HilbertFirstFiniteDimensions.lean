import Q473HilbertFirstChartDimensions
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_finite_chart_dimensions1113 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
    (I : U.I₀ → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (V : ∀ i, I i → Set (closure (Set.range (U.f i))))
    (op : ∀ i t, IsOpen (V i t))
    (covers : ∀ i x, ∃ t, x ∈ V i t)
    (localDim : ∀ i, (∀ t, IsOpen (V i t)) → (∀ x, ∃ t, x ∈ V i t) →
      topologicalKrullDim (closure (Set.range (U.f i))) =
        ⨆ t, topologicalKrullDim (V i t))
    (rank : ∀ i, I i → ℕ)
    (dim : ∀ i t, topologicalKrullDim (V i t) = (rank i t : WithBot ℕ∞))
    (compare : ∀ i j, ∀ t : I i, ∃ r : I j, rank i t ≤ rank j r)
    (drop : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim C.val < topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    ∃ i ≤ j, scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit codes (j+1) = Option.some i ∧
      (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (codes i))
          (Empty.elim : Empty → L)) ∧
      ∃! g : X ⟶ Y, (∀ t, U.f t ≫ g = H.maps U p families t) ∧ g ≫ q = p ∧ IsIso g := by
  classical
  have maximum (i : U.I₀) : ∃ t : I i,
      topologicalKrullDim (closure (Set.range (U.f i))) = (rank i t : WithBot ℕ∞) := by
    obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ (rank i) Finset.univ_nonempty
    refine ⟨t, ?_⟩
    rw [localDim i (op i) (covers i)]
    apply le_antisymm
    · refine iSup_le fun r => ?_
      rw [dim i r]
      exact_mod_cast ht r (Finset.mem_univ _)
    · rw [← dim i t]
      exact le_iSup (fun r => topologicalKrullDim (V i r)) t
  have upper (i l : U.I₀) :
      topologicalKrullDim (closure (Set.range (U.f i))) ≤
        topologicalKrullDim (closure (Set.range (U.f l))) := by
    obtain ⟨t, ht⟩ := maximum i
    obtain ⟨r, hr⟩ := compare i l t
    rw [ht, localDim l (op l) (covers l)]
    refine le_trans ?_ (le_iSup (fun a => topologicalKrullDim (V l a)) r)
    rw [dim l r]
    exact_mod_cast hr
  exact hilbert_first_chart_dimensions1113 U p q refs H u families α field rep valid orbit
    codes D j hj semantic ambient charts d hn dn models cover irr
    (fun i l => le_antisymm (upper i l) (upper l i)) drop
end Q473Plus.Effect.Payload
