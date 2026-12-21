import Q473HilbertFrameDecoded
import HilbertSharedAtlas
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

attribute [local instance] HilbertSharedAtlas.ag HilbertSharedAtlas.mod HilbertSharedAtlas.fd
theorem hilbertFrameUnique473 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] [Field L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n r : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    [Encodable (PresentationCode K n)] (fallback : PresentationCode K n)
    (k i : ℕ)
    (hit : scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
      (decodeAtlas1113 fallback) k = Option.some i)
    (w : HilbertSharedAtlas (L := L) H u U p families r valid orbit (decodeAtlas1113 fallback i)) :
    ∀ z : {x : Fin n → L // Query.holds (id : K → K) valid x},
      ∃! y : markedPoints q L,
        (∃ a : hilbertChartPoints U p L, H.classify _ (H.fibre (families a.1) a.2) = y) ∧
        ∃ b, w.encode _ (pullback.fst u y.val) (pullback.snd u y.val) b = z.val := by
  letI := w.immersed
  letI := w.chartsMono
  let c := HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom
  have image := HilbertParameterCode.immersedImage U w.emb w.mono w.chart w.v w.nz
    w.geom w.support w.unit w.meet
  let enc := fun y : markedPoints q L => w.encode _ (pullback.fst u y.val) (pullback.snd u y.val)
  let act := fun y : markedPoints q L =>
    (show HilbertFrameAction (id : K → K) orbit (enc y) from
      ⟨w.I,w.arity,w.cones y,w.admissible,w.code,w.rep y,w.test⟩)
  have recovered := hilbertFrameDecoded473 H u U p families α field rep valid orbit fallback k i hit
    c image w.V enc act (by
      intro a
      obtain ⟨e,h₁,h₂⟩ := H.universalChartFibre u U p families a
      refine ⟨(w.sections e).trans (H.chartFrameOfDimension u U p families w.V w.sections w.dim a), ?_⟩
      unfold enc
      rw [w.invariant e, h₁, h₂]
      exact w.graph a)
  have forget := hilbertForgetCones H (V := fun y => w.V (pullback u y.val))
    w.cones enc w.code w.rep w.recover w.correct
  intro z
  obtain ⟨a,b,hb⟩ := recovered z
  refine ⟨H.classify _ (H.fibre (families a.1) a.2), ⟨⟨a,rfl⟩, b,hb⟩, ?_⟩
  rintro y ⟨_,c,hc⟩
  exact forget y _ c b (hc.trans hb.symm)

#print axioms hilbertFrameUnique473
end Q473Plus.Effect.Payload
