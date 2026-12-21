import Q473HilbertMatrixSample
import Q473HilbertCheckedActualGraph
import Q473HilbertChartSample

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.FiniteProof.Extend19
set_option maxHeartbeats 7500000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y Z : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    {H : FineHilbertRepresentation q} {u : Z ⟶ Y} {U : X.OpenCover.{0}}
    {p : X ⟶ Spec (.of K)} {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)} {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}

theorem HilbertEmbeddedCones.actualGraphComparison473
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (separate : ∀ a b : hilbertChartPoints U p L,
      chartImage U p a = chartImage U p b ↔
      H.classify _ (H.fibre (families a.1) a.2) = H.classify _ (H.fibre (families b.1) b.2))
    (x z : Fin n → L) (t s : Fin D.1 → L)
    (hx : w.actualGraph473 x t) (hz : w.actualGraph473 z s) :
    Query.holds (id : K → K) orbit (Sum.elim x z) ↔ t = s := by
  obtain ⟨a,c,rfl,rfl⟩ := hx
  obtain ⟨b,d,rfl,rfl⟩ := hz
  let y := fun a : hilbertChartPoints U p L => H.classify _ (H.fibre (families a.1) a.2)
  let f := fun t => HilbertConeEncode.f (w.cones t) w.code (w.framed t)
  let act : ∀ t, HilbertFrameAction (id : K → K) orbit (f t) := fun t =>
    ⟨w.I,w.arity,w.cones t,w.admissible,w.code,
      HilbertConeEncode.rep (w.cones t) w.code (w.framed t),w.test⟩
  let param := HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom
  change Query.holds (id : K → K) orbit (Sum.elim (f (y a) c) (f (y b) d)) ↔
    param.encode (chartImage U p a) = param.encode (chartImage U p b)
  constructor
  · intro h
    obtain ⟨e, he⟩ := (act (y a)).reflect c _ h
    apply congrArg param.encode
    apply (separate a b).mpr
    exact hilbertSeparateCones (V := fun _ : markedPoints q L => Fin r → L)
      w.cones w.classify (y a) (y b) (c.trans e) d
      (congrArg Subtype.val (w.code.injective he))
  · intro h
    have eq : y a = y b := (separate a b).mp (param.injective h)
    rw [eq]
    exact (act (y b)).action.1 c d

theorem HilbertEmbeddedCones.actualGraphSource473
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (x : Fin n → L) (t : Fin D.1 → L) (h : w.actualGraph473 x t) :
    Query.holds (id : K → K) valid x ∧ Query.holds (id : K → K) orbit (Sum.elim x x) := by
  obtain ⟨a,b,rfl,_⟩ := h
  let y := H.classify _ (H.fibre (families a.1) a.2)
  let f := HilbertConeEncode.f (w.cones y) w.code (w.framed y)
  let act : HilbertFrameAction (id : K → K) orbit f :=
    ⟨w.I,w.arity,w.cones y,w.admissible,w.code,
      HilbertConeEncode.rep (w.cones y) w.code (w.framed y),w.test⟩
  exact ⟨w.legal ⟨_,w.framed y b⟩, act.action.1 b b⟩

#print axioms HilbertEmbeddedCones.actualGraphComparison473
#print axioms HilbertEmbeddedCones.actualGraphSource473
end Q473Plus.Effect.Payload
