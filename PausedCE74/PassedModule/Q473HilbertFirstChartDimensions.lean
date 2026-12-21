import Q473HilbertFirstPureClassification
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_chart_dimensions1113 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
    (pure : ∀ i j, topologicalKrullDim (closure (Set.range (U.f i))) =
      topologicalKrullDim (closure (Set.range (U.f j))))
    (drop : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim C.val < topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    ∃ i ≤ j, scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit codes (j+1) = Option.some i ∧
      (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (codes i))
          (Empty.elim : Empty → L)) ∧
      ∃! g : X ⟶ Y, (∀ t, U.f t ≫ g = H.maps U p families t) ∧ g ≫ q = p ∧ IsIso g := by
  have chart : ∀ x : X, ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V := by
    intro x
    obtain ⟨i, y, hy⟩ := cover x
    exact ⟨_, (U.f i).isOpenEmbedding.isOpen_range, irr i, y, hy⟩
  have coverComponent (C : irreducibleComponents X) :
      ∃ i, C.val = closure (Set.range (U.f i)) := by
    obtain ⟨x, hx⟩ := C.property.1.1
    obtain ⟨i, y, hy⟩ := cover x
    have ho := (U.f i).isOpenEmbedding.isOpen_range
    have sub : Set.range (U.f i) ⊆ C.val := by
      intro z hz
      let W : irreducibleComponents X :=
        ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
      have e := (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho (irr i)
        (show x ∈ Set.range (U.f i) from ⟨y,hy⟩) C hx).trans
          (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho (irr i) hz W
            mem_irreducibleComponent).symm
      rw [e]
      exact mem_irreducibleComponent
    refine ⟨i, Set.Subset.antisymm ?_ (closure_minimal sub (isClosed_of_mem_irreducibleComponents C.val C.property))⟩
    intro z hz
    rw [mem_closure_iff]
    intro V hV hzV
    obtain ⟨w, _, hwV, hw⟩ := C.property.1.2 V (Set.range (U.f i)) hV ho
      ⟨z, hz, hzV⟩ ⟨x, hx, y, hy⟩
    exact ⟨w, hwV, hw⟩
  refine hilbert_first_pure_classification1113 U p q refs H u families α field rep valid orbit
    codes D j hj semantic ambient charts d hn dn models chart ?_ drop
  intro g hg hp W hit C missing
  obtain ⟨i,hi⟩ := coverComponent W
  obtain ⟨j,hj⟩ := coverComponent C
  rw [hi,hj]
  exact (pure i j).le
end Q473Plus.Effect.Payload




