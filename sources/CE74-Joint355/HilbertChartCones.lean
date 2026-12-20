import HilbertRelativeAtlas
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
structure HilbertChartCones {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) where
  P : Scheme.{0}
  emb : X ⟶ P
  mono : Mono (prod.lift p emb)
  [immersed : IsPreimmersion (prod.lift p emb)]
  chart : ∀ j : Fin D.1, Spec (.of (MvPolynomial {i : Fin D.1 // i ≠ j} K)) ⟶ P
  [chartsMono : ∀ j, Mono (chart j)]
  v : markedPoints p L → Fin D.1 → L
  nz : ∀ x, ∃ i, v x i ≠ 0
  geom : ∀ x (j : Fin D.1), v x j ≠ 0 →
    HilbertParameterCode.pivotPoint K j (v x) ≫ chart j = x.val ≫ emb
  support : ∀ (x : markedPoints p L) j (z : Fin D.1 → L),
    HilbertParameterCode.pivotPoint K j z ≫ chart j = x.val ≫ emb → v x j ≠ 0
  unit : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → HilbertParameterCode.FirstUnit x
  meet : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → ∀ j, x j ≠ 0 →
    Nonempty ↥(pullback (prod.lift p emb)
      (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (HilbertParameterCode.pivotPoint K j x ≫ chart j)))
  g : X ⟶ Y
  restrict : ∀ i, U.f i ≫ g = H.maps U p families i
  base : g ≫ q = p
  zero : Y ⟶ E
  hz : zero ≫ u = 𝟙 Y
  f : markedPoints q L → ((Fin r → L) ≃ₗ[L] (Fin r → L)) → Fin n → L
  graph : ∀ a : hilbertChartPoints U p L, ∃ b,
      Joint.relation D.2.2.2 (id : K → K)
        (f (H.classify _ (H.fibre (families a.1) a.2)) b)
        ((HilbertParameterCode.ofMovingPivot U emb mono chart v nz geom).localCode a)
  I : Type
  arity : I → Type
  cones : ∀ y : markedPoints q L, ∀ i, Set (arity i → (Fin r → L))
  admissible : (∀ i, Set (arity i → Fin r → L)) → Prop
  code : {s // admissible s} ↪ (Fin n → L)
  rep : ∀ (y : markedPoints q L) (a : (Fin r → L) ≃ₗ[L] (Fin r → L)),
    hilbertFrameCode code (f y a)
      (hilbertPush (fun v => a v) (cones y))
  test : ∀ x z : Fin n → L, Query.holds (id : K → K) orbit (Sum.elim x z) ↔
    ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
      hilbertConeTransport (hilbertFrameCode code) A x z
  legal : ∀ s, Query.holds (id : K → K) valid (code s)
  separate : ∀ (y z : markedPoints q L) (a b : (Fin r → L) ≃ₗ[L] (Fin r → L)),
    hilbertPush (fun v => a v) (cones y) = hilbertPush (fun v => b v) (cones z) → y = z

theorem HilbertChartCones.relative {K L : Type} [Field K] [NumberField K]
    [Algebra K ℂ] [Encodable K] [DecidableEq K] [Field L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (w : HilbertChartCones (L := L) H u U p families r valid orbit D) :
    Nonempty (HilbertRelativeAtlas (L := L) H u U p families r valid orbit D) := by
  letI := w.immersed
  letI := w.chartsMono
  let param := HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom
  have image := HilbertParameterCode.immersedImage U w.emb w.mono w.chart w.v w.nz
    w.geom w.support w.unit w.meet
  let act : ∀ y, HilbertFrameAction (id : K → K) orbit (w.f y) :=
    fun y => ⟨w.I,w.arity,w.cones y,w.admissible,w.code,w.rep y,w.test⟩
  have dec := hilbertDecodedFrames H u U p families α field rep valid orbit D ok
    param image (fun _ => Fin r → L) w.f act w.graph
  choose chart frame read using dec
  let z := fun s => (⟨w.code s, w.legal s⟩ : {x : Fin n → L // Query.holds (id : K → K) valid x})
  let recover := fun s => H.fibre (families (chart (z s)).1) (chart (z s)).2
  refine ⟨{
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
    recover := recover
    correct := ?_ }⟩
  intro y a h
  let s := (⟨hilbertPush (fun v => a v) (w.cones y), h⟩ : {t // w.admissible t})
  apply (H.classify (Spec.map (CommRingCat.ofHom (algebraMap K L)))).injective
  rw [Equiv.apply_symm_apply]
  apply w.separate _ _ (frame (z s)) a
  obtain ⟨ht, et⟩ := w.rep (H.classify _ (recover s)) (frame (z s))
  have eq := w.code.injective (et.trans (read (z s) : w.f _ _ = w.code s))
  exact congrArg Subtype.val eq

#print axioms HilbertChartCones.relative
end Q473Plus.Effect.Payload
