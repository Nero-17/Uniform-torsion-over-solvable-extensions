import Q473HilbertChartOrbitData

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

/-- Pass from a single accepted chart to the orbit data without a separate
search hit or an interpretation for every candidate in a list. -/
theorem c02_single_chart {K : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n : ℕ}
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : PresentationCode K n)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit code = true)
    {X Y : Scheme.{0}} (cover : X.OpenCover.{0})
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) (f : ∀ i, cover.X i ⟶ Y)
    (t : HilbertChartInterpretation cover p q f (id : K → K) valid orbit code ℂ) :
    Nonempty (HilbertOrbitData cover p q f ℂ) := by
  have correct := fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
  letI := t.groupW
  letI := t.moduleW
  letI := t.groupV
  letI := t.moduleV
  exact hilbert_frame_check cover p q f (id : K → K) 1
    (fieldDecision decideAtlas α field rep) correct valid orbit code ok
    t.encode t.inj t.image t.data t.rel t.embed t.frames t.change t.reflect
    t.forget t.complete t.evaluation

end Q473Plus.Effect.Payload
