import Q473HilbertChartOrbitHit
import HilbertRecognize

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

theorem chartOrbitHit_data {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ}
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E U : List (EquationCode J)) (xs : List (J × Fin d → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (hit : chartOrbitHit α table a E U xs valid orbit code
      (fieldDecision decideAtlas α field rep) = true)
    {X Y : Scheme.{0}} (cover : X.OpenCover.{0})
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) (f : ∀ i, cover.X i ⟶ Y) :
    ∃ x ∈ xs, runFieldChart α table d a E U [x] = true ∧
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
        (Empty.elim : Empty → ℂ) ∧
      (HilbertChartInterpretation cover p q f (id : K → K) valid orbit (code x) ℂ →
        Nonempty (HilbertOrbitData cover p q f ℂ)) := by
  unfold chartOrbitHit at hit
  obtain ⟨x, hx, h⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true] at h
  obtain ⟨localHit, ok⟩ := h
  have correct := fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
  refine ⟨x, hx, localHit, (correct (Query.orbitSentence 1 valid orbit (code x))).mp ok, ?_⟩
  intro t
  letI := t.groupW
  letI := t.moduleW
  letI := t.groupV
  letI := t.moduleV
  exact hilbert_frame_check cover p q f (id : K → K) 1
    (fieldDecision decideAtlas α field rep) correct valid orbit (code x) ok
    t.encode t.inj t.image t.data t.rel t.embed t.frames t.change t.reflect
    t.forget t.complete t.evaluation

#print axioms chartOrbitHit_data
end Q473Plus.Effect.Payload

