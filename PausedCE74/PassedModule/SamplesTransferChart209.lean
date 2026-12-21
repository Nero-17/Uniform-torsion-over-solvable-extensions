import SamplesSharedOrbit207

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem transferChart209 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{0}} (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (q : Y ⟶ Spec (.of K)) (f : ∀ i, U.X i ⟶ Y)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D C : PresentationCode K n)
    (old : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D)
      (Empty.elim : Empty → L))
    (fresh : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit C)
      (Empty.elim : Empty → L))
    (w : HilbertChartInterpretation U p q f id valid orbit D L) :
    Nonempty (HilbertChartInterpretation U p q f id valid orbit C L) := by
  classical
  have first := (Query.orbitSentence_spec (id : K → K) 1 valid orbit D
    (Empty.elim : Empty → L)).mp old
  have second := (Query.orbitSentence_spec (id : K → K) 1 valid orbit C
    (Empty.elim : Empty → L)).mp fresh
  choose lift hl using fun x : markedPoints p L => hilbert_chart_surjective U p L x
  have seed (x : markedPoints p L) :
      Joint.relation D.2.2.2 (id : K → K) (w.data (lift x)) (w.encode x) := by
    have h := w.rel (lift x)
    rw [hl] at h
    exact h
  choose encode he using fun x => second.full _ (first.source _ _ (seed x))
  have graph (x : markedPoints p L) (z : Fin n → L) :
      Joint.relation C.2.2.2 (id : K → K) z (encode x) ↔
      Joint.relation D.2.2.2 (id : K → K) z (w.encode x) :=
    ⟨fun h => first.transport _ _ _ (seed x) (second.fiber _ _ _ (he x) h),
      fun h => second.transport _ _ _ (he x) (first.fiber _ _ _ (seed x) h)⟩
  refine ⟨{
    encode := encode
    inj := ?_
    image := ?_
    data := w.data
    rel := fun a => (graph _ _).mpr (w.rel a)
    W := w.W
    groupW := w.groupW
    moduleW := w.moduleW
    V := w.V
    groupV := w.groupV
    moduleV := w.moduleV
    embed := w.embed
    frames := w.frames
    change := w.change
    reflect := w.reflect
    forget := w.forget
    complete := w.complete
    evaluation := w.evaluation }⟩
  · intro x y h
    have hx := he x
    rw [h] at hx
    exact w.inj (first.single _ _ _ (seed x) ((graph y _).mp hx))
  · intro y hy
    obtain ⟨z,hz⟩ := second.covered y hy
    obtain ⟨t,ht⟩ := first.full z (second.source _ _ hz)
    obtain ⟨x,hx⟩ := w.image t (first.target _ _ ht)
    rw [← hx] at ht
    exact ⟨x,second.single _ _ _ ((graph x z).mpr ht) hz⟩

#print axioms transferChart209
end Q473Plus.Effect.Payload
