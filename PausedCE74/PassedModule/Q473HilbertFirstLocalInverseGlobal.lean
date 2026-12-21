import Q473HilbertFirstClassificationPullback
import Q473HilbertJointDirectOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_local_inverse_global473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
        h ≫ p = q ∧
        (∀ k : Y ⟶ X, (∀ t, H.maps U p families t ≫ k = U.f t) ↔ k = h) ∧
        ∀ (T : Scheme.{0}) (a : T ⟶ Y) (b : T ⟶ X), b ≫ g = a ↔ b = a ≫ h := by
  obtain ⟨i, le, hit, sem, g, h, hg, hp, left, right, _, _⟩ :=
    hilbert_first_classification_pullback473 U p q refs H u families α field rep valid orbit
      codes D j hj semantic ambient charts
  refine ⟨i, le, hit, sem, g, h, hg, hp, left, right, ?_, ?_, ?_⟩
  · rw [← hp, ← Category.assoc, left, Category.id_comp]
  · intro k
    constructor
    · intro localEq
      have eq : g ≫ k = 𝟙 X := by
        apply U.hom_ext
        intro t
        rw [← Category.assoc, hg t, localEq t, Category.comp_id]
      calc
        k = (h ≫ g) ≫ k := by rw [left, Category.id_comp]
        _ = h := by rw [Category.assoc, eq, Category.comp_id]
    · intro eq t
      rw [eq]
      rw [← hg t, Category.assoc, right, Category.comp_id]
  · intro T a b
    constructor
    · intro eq
      rw [← eq, Category.assoc, right, Category.comp_id]
    · intro eq
      rw [eq]
      rw [Category.assoc, left, Category.comp_id]
#print axioms hilbert_first_local_inverse_global473
end Q473Plus.Effect.Payload
