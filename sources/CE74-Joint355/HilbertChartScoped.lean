import HilbertChartCones
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem HilbertChartCones.scoped {K L : Type} [Field K] [NumberField K]
    [Algebra K ℂ] [Encodable K] [DecidableEq K] [Field L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (cones : HilbertChartCones (L := L) H u U p families r valid orbit D) :
    Nonempty (HilbertScopedFamily (L := L) H u U p families r valid orbit D) := by
  obtain ⟨rel⟩ := HilbertChartCones.relative H u U p families r valid orbit D α field rep ok cones
  obtain ⟨w⟩ := HilbertRelativeAtlas.shared H u U p families r valid orbit D α field rep ok rel
  have seed : Nonempty (HilbertSeedData (L := L) H u U p families r valid orbit D) := by
    letI := w.ag
    letI := w.mod
    letI := w.fd
    letI := w.immersed
    letI := w.chartsMono
    let c := HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom
    have image := HilbertParameterCode.immersedImage U w.emb w.mono w.chart w.v w.nz
      w.geom w.support w.unit w.meet
    let enc := fun y : markedPoints q L => w.encode _ (pullback.fst u y.val) (pullback.snd u y.val)
    let act := fun y : markedPoints q L =>
      (show HilbertFrameAction (id : K → K) orbit (enc y) from
        ⟨w.I,w.arity,w.cones y,w.admissible,w.code,w.rep y,w.test⟩)
    have recovered := hilbertDecodedFrames H u U p families α field rep valid orbit D ok
      c image w.V enc act (by
        intro a
        obtain ⟨e,h₁,h₂⟩ := H.universalChartFibre u U p families a
        refine ⟨(w.sections e).trans (H.chartFrameOfDimension u U p families w.V w.sections w.dim a), ?_⟩
        unfold enc
        rw [w.invariant e, h₁, h₂]
        exact w.graph a)
    choose a b hb using recovered
    exact HilbertSeedAtlas.seedData H u U p families r valid orbit D {
      V := w.V
      ag := w.ag
      mod := w.mod
      sections := w.sections
      encode := w.encode
      invariant := w.invariant
      param := c
      image := HilbertParameterCode.immersedImage U w.emb w.mono w.chart w.v w.nz
        w.geom w.support w.unit w.meet
      g := w.g
      restrict := w.restrict
      base := w.base
      fd := w.fd
      dim := w.dim
      graph := w.graph
      action := act
      stable := fun x => hilbertFieldStable α field rep valid orbit D ok (c.encode x)
      point := fun z => H.classify _ (H.fibre (families (a z).1) (a z).2)
      basis := b
      roundtrip := hb
      legal := fun y t => by obtain ⟨h,e⟩ := w.rep y t; rw [← e]; exact w.legal _
      forget := hilbertForgetCones H (V := fun y => w.V (pullback u y.val)) w.cones enc w.code w.rep w.recover w.correct }
  
  
  obtain ⟨v⟩ := seed
  obtain ⟨a⟩ := HilbertSeedData.globalData H u U p families r valid orbit D v
  exact HilbertGlobalData.scoped H u U p families r valid orbit D a

#print axioms HilbertChartCones.scoped
end Q473Plus.Effect.Payload
