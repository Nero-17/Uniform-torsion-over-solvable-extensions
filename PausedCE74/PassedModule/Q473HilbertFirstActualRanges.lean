import Q473HilbertFirstChartIntersections
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Scheme.IdealSheafData Topology
theorem hilbert_first_actual_ranges1113 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
    (affineDim : ∀ (S : Closeds X) [IsIntegral (vanishingIdeal S).subscheme]
      (g : X ⟶ Y), g ≫ q = p →
      ∀ h : ((vanishingIdeal S).subschemeι ≫ g)
          (genericPoint (vanishingIdeal S).subscheme) = genericPoint Y,
      letI := ((branchGenericMap ((vanishingIdeal S).subschemeι ≫ g) h).comp
          (algebraMap K Y.functionField)).toAlgebra
      ∀ (R : CommRingCat.{0}) [IsIntegral (Spec R)]
        (i : Spec R ⟶ (vanishingIdeal S).subscheme) [IsOpenImmersion i]
        (hit : i (genericPoint (Spec R)) = genericPoint (vanishingIdeal S).subscheme),
        ∃ m : ℕ, topologicalKrullDim (Spec R) = m ∧
        letI := ((branchGenericMap i hit).comp
          (algebraMap K (vanishingIdeal S).subscheme.functionField)).toAlgebra
        Algebra.trdeg K (Spec R).functionField = m)
    (irr : ∀ i, IsIrreducible (Set.range (U.f i)))
    (rank : ℕ)
    (dim : ∀ j, topologicalKrullDim (Set.range (U.f j)) = rank)
    (drop : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim C.val < topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    ∃ i ≤ j, scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit codes (j+1) = Option.some i ∧
      (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (codes i))
          (Empty.elim : Empty → L)) ∧
      ∃! g : X ⟶ Y, (∀ t, U.f t ≫ g = H.maps U p families t) ∧ g ≫ q = p ∧ IsIso g := by
  refine hilbert_first_chart_intersections1113 U p q refs H u families α field rep valid orbit
    codes D j hj semantic ambient charts d hn dn affineDim irr rank ?_ drop
  rintro i j ⟨x,hx,hc⟩
  have oj : IsOpen (Set.range (U.f j)) := (U.f j).isOpenEmbedding.isOpen_range
  have oi : IsOpen (Set.range (U.f i)) := (U.f i).isOpenEmbedding.isOpen_range
  obtain ⟨w,hwj,hwi⟩ := mem_closure_iff.mp hc _ oj hx
  have sub : Set.range (U.f j) ⊆ closure (Set.range (U.f i)) := by
    intro z hz
    apply mem_closure_iff.mpr
    intro V hV hzV
    obtain ⟨y,_,hyV,hyi⟩ := (irr j).2 V (Set.range (U.f i)) hV oi
      ⟨z,hz,hzV⟩ ⟨w,hwj,hwi⟩
    exact ⟨y,hyV,hyi⟩
  let e : ((Subtype.val : closure (Set.range (U.f i)) → X) ⁻¹' Set.range (U.f j)) ≃ₜ
      Set.range (U.f j) :=
    { toFun := fun y => ⟨y.val.val,y.property⟩
      invFun := fun y => ⟨⟨y.val,sub y.property⟩,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).trans (dim j)
end Q473Plus.Effect.Payload
