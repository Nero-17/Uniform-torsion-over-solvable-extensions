import Q473HilbertFibrePresentation
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

open UniformBombieriLang.BirationalTypes
open GeometricFamily GeometricFamily.Ranked Degree GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000
theorem hilbert_family_presentation473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Encodable (J × Fin d → K)]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ)
    (E U : List (EquationCode J))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (b : Spec (.of K) ⟶ (coefficientFamily {F | ∃ s ∈ E, decodeEquation (chartAtoms α table) s = F} d).B)
    (hb : (coefficientFamily {F | ∃ s ∈ E, decodeEquation (chartAtoms α table) s = F} d).valid b) :
    ∃ (a : Fin d → K) (coords : (coefficientFamily {F | ∃ s ∈ E, decodeEquation (chartAtoms α table) s = F} d).points b ↪ coefficientFibre {F | ∃ s ∈ E, decodeEquation (chartAtoms α table) s = F} d a),
    ∀ point : (coefficientFamily {F | ∃ s ∈ E, decodeEquation (chartAtoms α table) s = F} d).points b,

    ∀ (opened : ∀ s ∈ U, ¬ ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a (coords point).val)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0)
    (classifies : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code (coords point).val))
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
        Nonempty (HilbertEmbeddedCones (L := L) H u Ucover p families ambient valid orbit (code x))),
    let test := fun ys => chartOrbitHit α table a E U ys valid orbit code
      (fieldDecision decideAtlas α field rep)
    ∃ i ≤ Encodable.encode [(coords point).val], (∀ j < i, hilbertListTest473 test j = false) ∧
      ∃ ys : List (J × Fin d → K), (Encodable.decode i : Option (List (J × Fin d → K))) = some ys ∧
        test ys = true ∧
        ∃ x ∈ ys, runFieldChart α table d a E U [x] = true ∧
          (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
            Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
              (Empty.elim : Empty → L)) ∧
          ∃! g : X ⟶ Y, (∀ t, Ucover.f t ≫ g = H.maps Ucover p families t) ∧ g ≫ q = p ∧ IsIso g := by
  obtain ⟨a,⟨coords⟩⟩ := coefficient_coordinates {F | ∃ s ∈ E, decodeEquation (chartAtoms α table) s = F} d b hb
  refine ⟨a,coords,?_⟩
  intro point
  intro opened classifies X Y iX iY Ucover p q sp qc ft sq sm refs Z H u families ambient charts
  exact hilbert_fibre_presentation473 α field rep table a E U valid orbit code (coords point)
    opened classifies Ucover p q refs H u families ambient charts
end Q473Plus.Effect.Payload

