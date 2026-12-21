import Q473HilbertFirstOverlapIso
import Q473HilbertPullClass
import Q473HilbertJointDirectOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_overlap_families473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
      ∀ i k : U.I₀, ∃ e : pullback (U.f i) (U.f k) ≅
          pullback (H.maps U p families i) (H.maps U p families k),
        ∀ (T : Scheme.{0}) (t : T ⟶ Spec (.of K))
          (a : T ⟶ pullback (U.f i) (U.f k))
          (b : T ⟶ pullback (H.maps U p families i) (H.maps U p families k)),
          a ≫ e.hom = b →
          ∀ (ha : (a ≫ pullback.fst (U.f i) (U.f k)) ≫ U.f i ≫ p = t)
            (hb : (b ≫ pullback.snd (H.maps U p families i) (H.maps U p families k)) ≫ U.f k ≫ p = t),
          H.pullClass473 (families i) (a ≫ pullback.fst (U.f i) (U.f k)) ha =
            H.pullClass473 (families k)
              (b ≫ pullback.snd (H.maps U p families i) (H.maps U p families k)) hb ∧
          b ≫ e.inv = a ∧
          b ≫ pullback.fst (H.maps U p families i) (H.maps U p families k) =
            a ≫ pullback.fst (U.f i) (U.f k) ∧
          b ≫ pullback.snd (H.maps U p families i) (H.maps U p families k) =
            a ≫ pullback.snd (U.f i) (U.f k) := by
  obtain ⟨idx, le, hit, sem, overlaps⟩ := hilbert_first_overlap_iso473 U p q refs H u families
    α field rep valid orbit codes D j hj semantic ambient charts
  refine ⟨idx, le, hit, sem, ?_⟩
  intro i k
  obtain ⟨e, fst, snd⟩ := overlaps i k
  refine ⟨e, ?_⟩
  intro T t a b ab ha hb
  have f : b ≫ pullback.fst (H.maps U p families i) (H.maps U p families k) =
      a ≫ pullback.fst (U.f i) (U.f k) := by rw [← ab, Category.assoc, fst]
  refine ⟨?_, ?_, f, ?_⟩
  · apply (H.classify t).injective
    apply Subtype.ext
    rw [H.pullClass473_val, H.pullClass473_val, ← f]
    change (b ≫ pullback.fst (H.maps U p families i) (H.maps U p families k)) ≫
        H.maps U p families i =
      (b ≫ pullback.snd (H.maps U p families i) (H.maps U p families k)) ≫
        H.maps U p families k
    rw [Category.assoc, pullback.condition, Category.assoc]
  · rw [← ab, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [← ab, Category.assoc, snd]
#print axioms hilbert_first_overlap_families473
end Q473Plus.Effect.Payload
