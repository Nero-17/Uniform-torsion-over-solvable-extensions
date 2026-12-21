import Q473HilbertFirstUniformDimensions
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Scheme.IdealSheafData Topology
theorem hilbert_first_affine_spectra1113 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
  refine hilbert_first_uniform_dimensions1113 U p q refs H u families α field rep valid orbit
    codes D j hj semantic ambient charts d hn dn ?_ cover irr V op covers rank dim drop
  intro S hS g hp h
  let B := (vanishingIdeal S).subscheme
  letI := ((branchGenericMap ((vanishingIdeal S).subschemeι ≫ g) h).comp
    (algebraMap K Y.functionField)).toAlgebra
  intro x
  let k := B.affineCover.idx x
  obtain ⟨y,hy⟩ := B.affineCover.covers x
  let R := Γ(B.affineCover.X k, ⊤)
  let i : Spec R ⟶ B := (B.affineCover.X k).isoSpec.inv ≫ B.affineCover.f k
  have hx : x ∈ Set.range i := by
    refine ⟨(B.affineCover.X k).isoSpec.hom y, ?_⟩
    change ((B.affineCover.X k).isoSpec.hom ≫
      (B.affineCover.X k).isoSpec.inv ≫ B.affineCover.f k) y = x
    rw [Iso.hom_inv_id_assoc]
    exact hy
  haveI : Nonempty (Spec R) := ⟨(B.affineCover.X k).isoSpec.hom y⟩
  haveI : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion i
  have hit : i (genericPoint (Spec R)) = genericPoint B := by
    obtain ⟨z,hz⟩ := IsOpen.mem_of_specializes i.isOpenEmbedding.isOpen_range
      (genericPoint_specializes x) hx
    have hs := (genericPoint_specializes z).map i.continuous
    rw [hz] at hs
    exact (hs.antisymm (genericPoint_specializes _)).eq
  obtain ⟨m,dm,hm⟩ := affineDim S g hp h R i hit
  exact ⟨Spec R,inferInstance,inferInstance,i,inferInstance,hit,m,hx,dm,hm⟩
end Q473Plus.Effect.Payload
