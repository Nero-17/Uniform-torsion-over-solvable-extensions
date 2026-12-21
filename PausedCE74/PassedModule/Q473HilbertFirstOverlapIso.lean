import Q473HilbertFirstLocalInverseGlobal
import Q473HilbertJointDirectOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_overlap_iso473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
      ∀ t s : U.I₀, ∃ e : pullback (U.f t) (U.f s) ≅
          pullback (H.maps U p families t) (H.maps U p families s),
        e.hom ≫ pullback.fst (H.maps U p families t) (H.maps U p families s) = pullback.fst (U.f t) (U.f s) ∧
        e.hom ≫ pullback.snd (H.maps U p families t) (H.maps U p families s) = pullback.snd (U.f t) (U.f s) := by
  obtain ⟨i, le, hit, sem, g, h, hg, _, _, right, _, _, _⟩ :=
    hilbert_first_local_inverse_global473 U p q refs H u families α field rep valid orbit
      codes D j hj semantic ambient charts
  refine ⟨i, le, hit, sem, ?_⟩
  intro t s
  have back : ∀ k, H.maps U p families k ≫ h = U.f k := by
    intro k
    rw [← hg k, Category.assoc, right, Category.comp_id]
  have fwd : pullback.fst (U.f t) (U.f s) ≫ H.maps U p families t =
      pullback.snd (U.f t) (U.f s) ≫ H.maps U p families s := by
    rw [← hg t, ← hg s, ← Category.assoc, pullback.condition, Category.assoc]
  have rev : pullback.fst (H.maps U p families t) (H.maps U p families s) ≫ U.f t =
      pullback.snd (H.maps U p families t) (H.maps U p families s) ≫ U.f s := by
    rw [← back t, ← back s, ← Category.assoc, pullback.condition, Category.assoc]
  let e : pullback (U.f t) (U.f s) ≅ pullback (H.maps U p families t) (H.maps U p families s) :=
    { hom := pullback.lift _ _ fwd
      inv := pullback.lift _ _ rev
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  exact ⟨e, by simp [e], by simp [e]⟩
#print axioms hilbert_first_overlap_iso473
end Q473Plus.Effect.Payload
