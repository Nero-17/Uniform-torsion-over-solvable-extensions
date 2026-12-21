import Q473HilbertSampleClassification
import Q473HilbertPullClass
import Q473HilbertDecodedClassification
import Q473HilbertChartSample
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

open UniformBombieriLang.BirationalTypes
open GeometricFamily GeometricFamily.Ranked Degree GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000
theorem hilbert_sample_identity_unique473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Encodable (J × Fin d → K)]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E U : List (EquationCode J)) (xs : List (J × Fin d → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (x : J × Fin d → K) (hx : x ∈ xs)
    (closed : ∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0)
    (opened : ∀ s ∈ U, ∃ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) ≠ 0)
    (classifies : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
      (Empty.elim : Empty → ℂ))
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (Ucover : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (Ucover.f i ≫ p))
    (ambient : ℕ)
    (charts : ∀ x, runFieldChart α table d a E U [x] = true →
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
        (Empty.elim : Empty → ℂ) →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u Ucover p families ambient valid orbit (code x))) :
    let test := fun ys => chartOrbitHit α table a E U ys valid orbit code
      (fieldDecision decideAtlas α field rep)
    ∃ i ≤ Encodable.encode xs, (∀ j < i, hilbertListTest473 test j = false) ∧
      ∃ ys : List (J × Fin d → K), (Encodable.decode i : Option (List (J × Fin d → K))) = some ys ∧
        test ys = true ∧
        ∃ x ∈ ys, runFieldChart α table d a E U [x] = true ∧
          (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
            Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
              (Empty.elim : Empty → L)) ∧
          ∃! g : X ⟶ Y, (∀ t, Ucover.f t ≫ g = H.maps Ucover p families t) ∧ g ≫ q = p ∧ IsIso g ∧
            ∀ hp : g ≫ q = p,
              (∀ t, H.pullClass473 (H.pullClass473 ((H.classify q).symm
                ⟨𝟙 Y, Category.id_comp q⟩) g hp) (Ucover.f t) rfl = families t) ∧
              ∀ B : H.Family p, (∀ t, H.pullClass473 B (Ucover.f t) rfl = families t) →
                B = H.pullClass473 ((H.classify q).symm ⟨𝟙 Y, Category.id_comp q⟩) g hp := by
  obtain ⟨i, bound, first, ys, decoded, hit, z, hz, chart, sem, g, ⟨hg, base, iso⟩, uniq⟩ :=
    hilbert_sample_classification473 α field rep table a E U xs valid orbit code x hx closed opened classifies
      Ucover p q refs H u families ambient charts
  refine ⟨i, bound, first, ys, decoded, hit, z, hz, chart, sem, g, ⟨hg, base, iso, ?_⟩, ?_⟩
  · intro hp
    have universal : (H.classify p (H.pullClass473 ((H.classify q).symm
        ⟨𝟙 Y, Category.id_comp q⟩) g hp)).val = g := by
      rw [H.pullClass473_val, Equiv.apply_symm_apply]
      exact Category.comp_id _
    constructor
    · intro t
      apply (H.classify _).injective
      apply Subtype.ext
      rw [H.pullClass473_val, universal]
      exact hg t
    · intro B res
      apply (H.classify p).injective
      apply Subtype.ext
      rw [universal]
      apply Ucover.hom_ext
      intro t
      rw [← H.pullClass473_val B (Ucover.f t) (rfl : Ucover.f t ≫ p = Ucover.f t ≫ p), res t]
      exact (hg t).symm
  · intro f hf
    exact uniq f ⟨hf.1, hf.2.1, hf.2.2.1⟩
end Q473Plus.Effect.Payload
