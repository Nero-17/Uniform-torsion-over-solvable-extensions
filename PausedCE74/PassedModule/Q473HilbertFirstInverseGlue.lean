import Q473HilbertFirstClassificationOpenCover
import Q473HilbertJointDirectOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_classification_inverse_glue473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
      (∃! h : Y ⟶ X, ∀ t, H.maps U p families t ≫ h = U.f t) ∧
      (∀ t s, pullback.fst (H.maps U p families t) (H.maps U p families s) ≫ U.f t =
        pullback.snd (H.maps U p families t) (H.maps U p families s) ≫ U.f s) ∧
      ∀ t s, H.maps U p families t ≫ q = U.f t ≫ p ∧
        IsOpen (Set.range (H.maps U p families t) ∩ Set.range (H.maps U p families s)) := by
  obtain ⟨i, le, hit, sem, unique, _, _, opened⟩ := hilbert_first_classification_open_cover473
    U p q refs H u families α field rep valid orbit codes D j hj semantic ambient charts
  obtain ⟨g, ⟨hg, hp, iso⟩, _⟩ := unique
  letI : IsIso g := iso
  have restrict : ∀ t, H.maps U p families t ≫ inv g = U.f t := by
    intro t
    rw [← hg t, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨i, le, hit, sem, ⟨inv g, restrict, ?_⟩, ?_, ?_⟩
  · intro h hh
    apply (cancel_epi g).mp
    apply U.hom_ext
    intro t
    rw [← Category.assoc, ← Category.assoc, hg t, hh t, restrict t]
  · intro t s
    calc
      _ = pullback.fst (H.maps U p families t) (H.maps U p families s) ≫
          H.maps U p families t ≫ inv g := by rw [restrict t]
      _ = pullback.snd (H.maps U p families t) (H.maps U p families s) ≫
          H.maps U p families s ≫ inv g := by
            rw [← Category.assoc, pullback.condition, Category.assoc]
      _ = _ := by rw [restrict s]
  · intro t s
    refine ⟨?_, opened t s⟩
    rw [← hg t, Category.assoc, hp]
#print axioms hilbert_first_classification_inverse_glue473
end Q473Plus.Effect.Payload
