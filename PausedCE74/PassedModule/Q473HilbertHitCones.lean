import Q473HilbertChartOrbitHit
import HilbertEmbeddedCones

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

set_option maxHeartbeats 5000000 in
theorem chartHitConesIso {K J : Type} [Field K] [NumberField K]
    [Algebra K ℂ] [Encodable K] [DecidableEq K] {n d : ℕ}
    {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p)) (ambient : ℕ)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E N : List (EquationCode J)) (xs : List (J × Fin d → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (hit : chartOrbitHit α table a E N xs valid orbit code
      (fieldDecision decideAtlas α field rep) = true) :
    ∃ x ∈ xs, runFieldChart α table d a E N [x] = true ∧
      Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (code x) = true ∧
      ((∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit (code x))) →
        ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g) := by
  unfold chartOrbitHit at hit
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true] at h
  obtain ⟨localHit, ok⟩ := h
  refine ⟨x,hx,localHit,ok,?_⟩
  intro chartsData
  refine recognize_hilbert_atlas U p q refs (H.maps U p families)
    (H.maps_base U p families) id 1 (fieldDecision decideAtlas α field rep)
    (fun L _ _ _ => fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct)
    valid orbit (code x) ok ?_
  intro L _ _ _
  obtain ⟨cones⟩ := chartsData L
  exact HilbertEmbeddedCones.interpret H u U p families ambient valid orbit (code x)
    α field rep ok cones

#print axioms chartHitConesIso
end Q473Plus.Effect.Payload

