import Q473HilbertFirstAtlas
import Q473HilbertJointDirectOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_embedded_classification1113 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
      ∃! g : X ⟶ Y, (∀ t, U.f t ≫ g = H.maps U p families t) ∧ g ≫ q = p ∧ IsIso g := by
  have ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (codes j) = true := by
    rw [hj]
    exact (fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
      (Query.orbitSentence 1 valid orbit D)).mpr semantic
  have spec := scanOrbit1113_spec (fieldDecision decideAtlas α field rep) 1 valid orbit codes (j+1)
  cases hit : scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit codes (j+1) with
  | none =>
    rw [hit] at spec
    exact False.elim (spec j (Nat.lt_succ_self j) ok)
  | some i =>
    rw [hit] at spec
    have le : i ≤ j := Nat.le_of_lt_succ spec.1

    obtain ⟨g,hg,hp,_,_,_,iso⟩ := hilbert_joint_direct_open473 U p q refs H u families
      α field rep valid orbit (codes i) spec.2.1 ambient (charts i le spec.2.1 spec.2.2)
    refine ⟨i, le, rfl, ?_, g, ⟨hg,hp,iso⟩, ?_⟩
    · intro L _ _ _
      exact (fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct
        (Query.orbitSentence 1 valid orbit (codes i))).mp spec.2.1
    · intro h hh
      apply U.hom_ext
      intro t
      exact (hh.1 t).trans (hg t).symm
end Q473Plus.Effect.Payload
