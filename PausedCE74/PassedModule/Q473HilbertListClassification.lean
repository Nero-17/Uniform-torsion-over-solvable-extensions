import Q473HilbertFirstEmbeddedClassification
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
def hilbert_list_codes473 {K : Type} {n : ℕ} {A : Type} [Encodable A]
    (code : List A → PresentationCode K n) (i : ℕ) : PresentationCode K n :=
  code (((Encodable.decode i : Option (List A))).getD [])

theorem hilbert_list_classification473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    {A : Type} [Encodable A] (code : List A → PresentationCode K n) (xs : List A)
    (semantic : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code xs))
      (Empty.elim : Empty → ℂ))
    (ambient : ℕ)
    (charts : ∀ ys : List A, Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (code ys) = true →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit (code ys))) :
    ∃ i ≤ Encodable.encode xs, scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
      (hilbert_list_codes473 code) (Encodable.encode xs + 1) = Option.some i ∧
      (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (hilbert_list_codes473 code i))
          (Empty.elim : Empty → L)) ∧
      ∃! g : X ⟶ Y, (∀ t, U.f t ≫ g = H.maps U p families t) ∧ g ≫ q = p ∧ IsIso g := by
  have recovered : hilbert_list_codes473 code (Encodable.encode xs) = code xs := by
    simp [hilbert_list_codes473, Encodable.encodek]
  apply hilbert_first_embedded_classification1113 U p q refs H u families α field rep valid orbit
    (hilbert_list_codes473 code) (code xs) (Encodable.encode xs) recovered semantic ambient
  intro i _ ok _
  exact charts (((Encodable.decode i : Option (List A))).getD []) ok
end Q473Plus.Effect.Payload


