import Q473HilbertActualGraphStable
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    {H : FineHilbertRepresentation q} {u : E ⟶ Y} {U : X.OpenCover.{0}}
    {p : X ⟶ Spec (.of K)} {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)} {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)

variable [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K] [IsAlgClosed L]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)

include ok in
theorem HilbertEmbeddedCones.checkedActualGraph473
    (x : Fin n → L) (t : Fin D.1 → L) :
    Joint.relation D.2.2.2 (id : K → K) x t ↔ w.actualGraph473 x t := by
  letI := w.immersed
  letI := w.chartsMono
  let param := HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom
  have image := HilbertParameterCode.immersedImage U w.emb w.mono w.chart w.v w.nz
    w.geom w.support w.unit w.meet
  have correct := fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct
  have check := (Query.orbitSentence_spec (id : K → K) 1 valid orbit D
    (Empty.elim : Empty → L)).mp ((correct _).mp ok)
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := param.cover image t (check.target _ _ hx)
    obtain ⟨b,hb⟩ := w.graph a
    let y := H.classify _ (H.fibre (families a.1) a.2)
    let z := HilbertConeEncode.f (w.cones y) w.code (w.framed y) b
    change Joint.relation D.2.2.2 (id : K → K) z (param.localCode a) at hb
    rw [ha] at hb
    exact w.actualGraphStable473 z x t ⟨a,b,rfl,ha⟩ (check.fiber _ _ _ hb hx)
  · rintro ⟨a,b,rfl,rfl⟩
    let y := H.classify _ (H.fibre (families a.1) a.2)
    let f := HilbertConeEncode.f (w.cones y) w.code (w.framed y)
    let act : HilbertFrameAction (id : K → K) orbit f :=
      ⟨w.I,w.arity,w.cones y,w.admissible,w.code,
        HilbertConeEncode.rep (w.cones y) w.code (w.framed y),w.test⟩
    obtain ⟨c,hc⟩ := w.graph a
    exact check.transport _ _ _ hc (act.action.1 c b)

include ok in
theorem HilbertEmbeddedCones.checkedActualCover473
    (x : markedPoints p L) :
    ∃ a : hilbertChartPoints U p L, chartImage U p a = x ∧
      ∀ b : (Fin r → L) ≃ₗ[L] (Fin r → L),
        let y := H.classify _ (H.fibre (families a.1) a.2)
        let z := HilbertConeEncode.f (w.cones y) w.code (w.framed y) b
        Query.holds (id : K → K) valid z ∧
          Joint.relation D.2.2.2 (id : K → K) z
            ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a) := by
  exact w.actualGraphCover473 (w.checkedActualGraph473 α field rep ok) x

#print axioms HilbertEmbeddedCones.checkedActualGraph473
#print axioms HilbertEmbeddedCones.checkedActualCover473
end
end Q473Plus.Effect.Payload
