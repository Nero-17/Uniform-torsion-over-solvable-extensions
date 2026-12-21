import Q473HilbertFibreUniversal
import Q473HilbertFibrePresentation
import Q473HilbertPullClass
import SearchRootCoordinates
import Q473HilbertSinglePresentation
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

open UniformBombieriLang.BirationalTypes
open GeometricFamily GeometricFamily.Ranked Degree GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000
theorem hilbert_list_fibre_universal473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Encodable (J × Fin d → K)]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E U : List (EquationCode J))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (z : coefficientFibre {F | ∃ s ∈ E, decodeEquation (chartAtoms α table) s = F} d a)
    (opened : ∀ s ∈ U, ¬ ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a z.val)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0)
    (classifies : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code z.val))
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
    ∀ (xs : List (J × Fin d → K)), test xs = true → ∃ i ≤ Encodable.encode xs, (∀ j < i, hilbertListTest473 test j = false) ∧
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
  intro test xs accepted
  obtain ⟨_, k, bound, ⟨ws, dec, good⟩, minimal⟩ := hilbertListFirst473 test xs accepted
  obtain ⟨i, _, first, ys, decoded, hit, witness, hz, chart, sem, unique⟩ :=
    hilbert_fibre_universal473 α field rep table a E U valid orbit code z opened classifies
      Ucover p q refs H u families ambient charts
  have same : i = k := by
    rcases lt_trichotomy i k with h | h | h
    · have fail := minimal i h
      have yes : hilbertListTest473 test i = true := by
        unfold hilbertListTest473
        rw [decoded]
        exact hit
      exact False.elim (Bool.false_ne_true (fail.symm.trans yes))
    · exact h
    · have fail := first k h
      have yes : hilbertListTest473 test k = true := by
        unfold hilbertListTest473
        rw [dec]
        exact good
      exact False.elim (Bool.false_ne_true (fail.symm.trans yes))
  subst k
  have sameList : ws = ys := Option.some.inj (dec.symm.trans decoded)
  subst ws
  exact ⟨i, bound, first, ys, decoded, hit, witness, hz, chart, sem, unique⟩
end Q473Plus.Effect.Payload
