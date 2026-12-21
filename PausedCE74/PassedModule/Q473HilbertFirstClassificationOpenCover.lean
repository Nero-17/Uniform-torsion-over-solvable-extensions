import Q473HilbertFirstEmbeddedClassification
import Q473HilbertJointDirectOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_classification_open_cover473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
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
        Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit (codes i))) :
    ∃ i ≤ j, scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit codes (j+1) = Option.some i ∧
      (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (codes i))
          (Empty.elim : Empty → L)) ∧
      (∃! g : X ⟶ Y, (∀ t, U.f t ≫ g = H.maps U p families t) ∧ g ≫ q = p ∧ IsIso g) ∧
      (⋃ t : U.I₀, Set.range (H.maps U p families t)) = Set.univ ∧
      (∀ t, IsOpenImmersion (H.maps U p families t)) ∧
      ∀ t s, IsOpen (Set.range (H.maps U p families t) ∩ Set.range (H.maps U p families s)) := by
  obtain ⟨i, le, hit, sem, unique⟩ := hilbert_first_embedded_classification1113
    U p q refs H u families α field rep valid orbit codes D j hj semantic ambient charts
  refine ⟨i, le, hit, sem, unique, ?_⟩
  obtain ⟨g, ⟨hg, _, iso⟩, _⟩ := unique
  letI : IsIso g := iso
  have op : ∀ t, IsOpenImmersion (H.maps U p families t) := by
    intro t
    rw [← hg t]
    infer_instance
  refine ⟨?_, op, ?_⟩
  · apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, hx⟩ := U.covers ((inv g) y)
    refine Set.mem_iUnion.mpr ⟨U.idx ((inv g) y), x, ?_⟩
    rw [← hg]
    change g (U.f (U.idx ((inv g) y)) x) = y
    rw [hx]
    change (inv g ≫ g) y = y
    rw [IsIso.inv_hom_id]
    rfl
  · intro t s
    letI : IsOpenImmersion (H.maps U p families t) := op t
    letI : IsOpenImmersion (H.maps U p families s) := op s
    exact (H.maps U p families t).isOpenEmbedding.isOpen_range.inter
      (H.maps U p families s).isOpenEmbedding.isOpen_range
#print axioms hilbert_first_classification_open_cover473
end Q473Plus.Effect.Payload
