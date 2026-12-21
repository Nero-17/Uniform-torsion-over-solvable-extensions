import Q473HilbertReachedClassifies
import Q473HilbertJointFrameOrbit
import Q473HilbertJointDirectFrames
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_reached_all_fields473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}}  
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ambient : ℕ)
    (w : HilbertEmbeddedCones (L := ℂ) H u U p families ambient valid orbit D)
    (matrix : ∀ (x : Fin n → ℂ) (t : Fin D.1 → ℂ),
      Joint.relation D.2.2.2 (id : K → K) x t ↔
      ∃ a : hilbertChartPoints U p ℂ,
        (HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a = t ∧
        ∃ A B : Matrix (Fin ambient) (Fin ambient) ℂ, A * B = 1 ∧ B * A = 1 ∧
          hilbertConeTransport (hilbertFrameCode w.code) A
            (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
              w.code (w.framed _) (LinearEquiv.refl ℂ _)) x)
    (separate : ∀ a b : hilbertChartPoints U p ℂ,
      chartImage U p a = chartImage U p b ↔
      H.classify _ (H.fibre (families a.1) a.2) = H.classify _ (H.fibre (families b.1) b.2))
    (codes : ∀ x : Fin n → ℂ, Query.holds (id : K → K) valid x →
      ∃ s, w.reachedCode473 s = x)
    (surj : Function.Surjective (fun a : hilbertChartPoints U p ℂ =>
      H.classify _ (H.fibre (families a.1) a.2)))
    (legal : ∀ y : markedPoints p ℂ, D.2.2.1.holds (id : K → K)
      ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).encode y))
    :
    Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D) (Empty.elim : Empty → L) ∧
      ∀ v : HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D,
        (∀ (x : Fin n → L) (t : Fin D.1 → L),
          Joint.relation D.2.2.2 (id : K → K) x t ↔ v.actualGraph473 x t) ∧
        (∀ x : Fin n → L, Query.holds (id : K → K) valid x ↔
          ∃ s, v.reachedCode473 s = x) ∧
        (∀ t : Fin D.1 → L, D.2.2.1.holds (id : K → K) t ↔
          ∃ a : hilbertChartPoints U p L,
            (HilbertParameterCode.ofMovingPivot U v.emb v.mono v.chart v.v v.nz v.geom).localCode a = t) := by
  have h := w.reachedClassifies473 matrix separate codes surj legal
  have ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true :=
    (fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
      (Query.orbitSentence 1 valid orbit D)).mpr h
  refine ⟨ok, ?_⟩
  intro L _ _ _
  have semantic := (fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct
    (Query.orbitSentence 1 valid orbit D)).mp ok
  refine ⟨semantic, ?_⟩
  intro v
  have check := (Query.orbitSentence_spec (id : K → K) 1 valid orbit D
    (Empty.elim : Empty → L)).mp semantic
  have graph := v.checkedActualGraph473 α field rep ok
  refine ⟨graph, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨t,ht⟩ := check.full x hx
      obtain ⟨a,b,rfl,_⟩ := (graph x t).mp ht
      let y := H.classify _ (H.fibre (families a.1) a.2)
      exact ⟨⟨_,v.reachedFramed473 y b⟩,rfl⟩
    · rintro ⟨s,rfl⟩
      exact v.reachedLegal473 s
  · intro t
    constructor
    · intro ht
      letI := v.immersed
      letI := v.chartsMono
      let param := HilbertParameterCode.ofMovingPivot U v.emb v.mono v.chart v.v v.nz v.geom
      have image := HilbertParameterCode.immersedImage U v.emb v.mono v.chart v.v v.nz
        v.geom v.support v.unit v.meet
      exact param.cover image t ht
    · rintro ⟨a,rfl⟩
      obtain ⟨b,hb⟩ := v.graph a
      exact check.target _ _ hb

#print axioms hilbert_reached_all_fields473
end Q473Plus.Effect.Payload
