import Q473HilbertFirstIdentityReconstruction
import Q473HilbertFirstClassification
import Q473HilbertIdentityBase
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_identity_coeff473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
          (∀ B : H.Family p, (∀ t, H.pullClass473 B (U.f t) rfl = families t) →
            B = H.pullClass473 ((H.classify q).symm ⟨𝟙 Y, Category.id_comp q⟩) g hp) ∧
          ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L] (z : markedPoints p L),
            Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (codes i))
              (Empty.elim : Empty → L) ∧
            (H.classify _ (H.fibre (H.pullClass473 ((H.classify q).symm
              ⟨𝟙 Y, Category.id_comp q⟩) g hp) z)).val = z.val ≫ g := by
  obtain ⟨i, le, hit, validAll, g, hg, iso, hp, res, uniq⟩ :=
    hilbert_first_identity_reconstruction1113 U p q refs H u families
      α field rep valid orbit codes D j hj semantic ambient charts
  refine ⟨i, le, hit, validAll, g, hg, iso, hp, res, uniq, ?_⟩
  intro L _ _ _ z
  refine ⟨validAll L, ?_⟩
  rw [H.naturality, H.pullClass473_val, Equiv.apply_symm_apply]
  exact congrArg (fun f : X ⟶ Y => z.val ≫ f) (Category.comp_id g)
end Q473Plus.Effect.Payload
