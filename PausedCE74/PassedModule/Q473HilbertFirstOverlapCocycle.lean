import Q473HilbertFirstOverlapIso
import Q473HilbertJointDirectOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_overlap_cocycle473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
      ∀ (t s k : U.I₀) (T : Scheme.{0})
        (a : T ⟶ pullback (U.f t) (U.f s)) (b : T ⟶ pullback (U.f s) (U.f k)),
        a ≫ pullback.snd (U.f t) (U.f s) = b ≫ pullback.fst (U.f s) (U.f k) →
        ∃! c : T ⟶ pullback (H.maps U p families t) (H.maps U p families k),
          c ≫ pullback.fst (H.maps U p families t) (H.maps U p families k) =
            a ≫ pullback.fst (U.f t) (U.f s) ∧
          c ≫ pullback.snd (H.maps U p families t) (H.maps U p families k) =
            b ≫ pullback.snd (U.f s) (U.f k) := by
  obtain ⟨i, le, hit, sem, overlaps⟩ := hilbert_first_overlap_iso473 U p q refs H u families
    α field rep valid orbit codes D j hj semantic ambient charts
  refine ⟨i, le, hit, sem, ?_⟩
  intro t s k T a b middle
  obtain ⟨e, fst, snd⟩ := overlaps t k
  have comm : (a ≫ pullback.fst (U.f t) (U.f s)) ≫ U.f t =
      (b ≫ pullback.snd (U.f s) (U.f k)) ≫ U.f k := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, middle,
      Category.assoc, pullback.condition, Category.assoc]
  refine ⟨pullback.lift _ _ comm ≫ e.hom, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, fst, pullback.lift_fst]
  · rw [Category.assoc, snd, pullback.lift_snd]
  · rintro c ⟨hc, hc'⟩
    apply pullback.hom_ext
    · rw [Category.assoc, fst, pullback.lift_fst, hc]
    · rw [Category.assoc, snd, pullback.lift_snd, hc']
#print axioms hilbert_first_overlap_cocycle473
end Q473Plus.Effect.Payload
