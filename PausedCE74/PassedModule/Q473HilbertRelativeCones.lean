import Q473HilbertConesUnique
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

attribute [local instance] HilbertSharedAtlas.ag HilbertSharedAtlas.mod HilbertSharedAtlas.fd
theorem hilbertRelativeUnique473 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
    (w : HilbertRelativeAtlas (L := L) H u U p families r valid orbit
      (decodeAtlas1113 fallback i)) :
    ∃ w : HilbertSharedAtlas (L := L) H u U p families r valid orbit
        (decodeAtlas1113 fallback i),
      ∀ z : {x : Fin n → L // Query.holds (id : K → K) valid x},
        ∃! y : markedPoints q L,
          (∃ a : hilbertChartPoints U p L, H.classify _ (H.fibre (families a.1) a.2) = y) ∧
          ∃ b, w.encode _ (pullback.fst u y.val) (pullback.snd u y.val) b = z.val := by
  let cones : HilbertChartCones (L := L) H u U p families r valid orbit
      (decodeAtlas1113 fallback i) := by
    refine {
      P := w.P
      emb := w.emb
      mono := w.mono
      immersed := w.immersed
      chart := w.chart
      chartsMono := w.chartsMono
      v := w.v
      nz := w.nz
      geom := w.geom
      support := w.support
      unit := w.unit
      meet := w.meet
      g := w.g
      restrict := w.restrict
      base := w.base
      zero := w.zero
      hz := w.hz
      f := w.f
      graph := w.graph
      I := w.I
      arity := w.arity
      cones := w.cones
      admissible := w.admissible
      code := w.code
      rep := w.rep
      test := w.test
      legal := w.legal
      separate := ?_ }
    intro y z a b he
    obtain ⟨ha,_⟩ := w.rep y a
    obtain ⟨hb,_⟩ := w.rep z b
    have same : (⟨hilbertPush (fun v => a v) (w.cones y),ha⟩ : {s // w.admissible s}) =
        ⟨hilbertPush (fun v => b v) (w.cones z),hb⟩ := Subtype.ext he
    apply (H.classify (Spec.map (CommRingCat.ofHom (algebraMap K L)))).symm.injective
    exact (w.correct y a ha).symm.trans ((congrArg w.recover same).trans (w.correct z b hb))
  exact hilbertConesUnique473 H u U p families α field rep valid orbit fallback k i hit cones

#print axioms hilbertRelativeUnique473
end Q473Plus.Effect.Payload
