import Q473HilbertFirstEmbeddedClassification
import Q473HilbertJointDirectOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_classification_pullback473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
      ∃ (g : X ⟶ Y) (h : Y ⟶ X), (∀ t, U.f t ≫ g = H.maps U p families t) ∧
        g ≫ q = p ∧ h ≫ g = 𝟙 Y ∧ g ≫ h = 𝟙 X ∧
        (∀ (T : Scheme.{0}) (a : T ⟶ Y),
          ∃! s : T ⟶ pullback a g,
            s ≫ pullback.fst a g = 𝟙 T ∧ s ≫ pullback.snd a g = a ≫ h) ∧
        ∀ (T : Scheme.{0}) (i k : U.I₀) (a : T ⟶ U.X i) (b : T ⟶ U.X k),
          a ≫ U.f i = b ≫ U.f k ↔ a ≫ H.maps U p families i = b ≫ H.maps U p families k := by
  obtain ⟨i, le, hit, sem, g, ⟨hg, hp, iso⟩, _⟩ := hilbert_first_embedded_classification1113
    U p q refs H u families α field rep valid orbit codes D j hj semantic ambient charts
  letI : IsIso g := iso
  refine ⟨i, le, hit, sem, g, inv g, hg, hp, IsIso.inv_hom_id g, IsIso.hom_inv_id g, ?_, ?_⟩
  · intro T a
    have comm : 𝟙 T ≫ a = (a ≫ inv g) ≫ g := by
      rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine ⟨pullback.lift _ _ comm, ⟨by simp, by simp⟩, ?_⟩
    rintro s ⟨hs, hs'⟩
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact hs
    · rw [pullback.lift_snd]
      exact hs'
  · intro T j k a b
    rw [← hg j, ← hg k, ← Category.assoc, ← Category.assoc]
    exact (cancel_mono g).symm
#print axioms hilbert_first_classification_pullback473
end Q473Plus.Effect.Payload
