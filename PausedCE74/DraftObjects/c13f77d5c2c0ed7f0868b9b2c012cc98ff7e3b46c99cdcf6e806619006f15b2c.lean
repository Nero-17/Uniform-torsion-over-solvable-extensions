import Q473HilbertFirstClassification
import Q473HilbertIdentityBase
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_identity_reconstruction1113 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
        Nonempty (HilbertChartCones (L := L) H u U p families ambient valid orbit (codes i))) :
    ∃ i ≤ j, scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit codes (j+1) = Option.some i ∧
      (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (codes i))
          (Empty.elim : Empty → L)) ∧
      ∃ g : X ⟶ Y, (∀ t, U.f t ≫ g = H.maps U p families t) ∧ IsIso g ∧
        ∃ hp : g ≫ q = p,
          (∀ t, H.pullClass473
            (H.pullClass473 ((H.classify q).symm ⟨𝟙 Y, Category.id_comp q⟩) g hp)
            (U.f t) rfl = families t) ∧
          ∀ B : H.Family p, (∀ t, H.pullClass473 B (U.f t) rfl = families t) →
            B = H.pullClass473 ((H.classify q).symm ⟨𝟙 Y, Category.id_comp q⟩) g hp := by
  obtain ⟨i, le, hit, validAll, g, ⟨hg, hp, iso⟩, _⟩ :=
    hilbert_first_classification1113 U p q refs H u families
      α field rep valid orbit codes D j hj semantic ambient charts
  have universal : (H.classify p
      (H.pullClass473 ((H.classify q).symm ⟨𝟙 Y, Category.id_comp q⟩) g hp)).val = g := by
    rw [H.pullClass473_val, Equiv.apply_symm_apply]
    exact Category.comp_id _
  refine ⟨i, le, hit, validAll, g, hg, iso, hp, ?_, ?_⟩
  · intro t
    apply (H.classify _).injective
    apply Subtype.ext
    rw [H.pullClass473_val, universal]
    exact hg t
  · intro B res
    apply (H.classify p).injective
    apply Subtype.ext
    rw [universal]
    apply U.hom_ext
    intro t
    have h := H.identityBase473 B (U.f t) (rfl : U.f t ≫ p = U.f t ≫ p)
    have eq := congrArg (fun A : H.Family (U.f t ≫ p) => (H.classify _ A).val)
      (h.trans (res t))
    dsimp only at eq
    rw [H.pullClass473_val, Equiv.apply_symm_apply] at eq
    exact (Category.comp_id _).symm.trans (eq.trans (hg t).symm)

end Q473Plus.Effect.Payload
