import HilbertExactClassified
import HilbertConeEncode
import HilbertSeparateCones
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
structure HilbertEmbeddedCones {K L : Type} [Field K] [Field L] [Algebra K L]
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
  I : Type
  arity : I → Type
  cones : ∀ y : markedPoints q L, ∀ i, Set (arity i → (Fin r → L))
  admissible : (∀ i, Set (arity i → Fin r → L)) → Prop
  code : {s // admissible s} ↪ (Fin n → L)
  framed : ∀ (y : markedPoints q L) (a : (Fin r → L) ≃ₗ[L] (Fin r → L)),
    admissible (hilbertPush (fun v => a v) (cones y))
  graph : ∀ a : hilbertChartPoints U p L, ∃ b,
      Joint.relation D.2.2.2 (id : K → K)
        (HilbertConeEncode.f (cones (H.classify _ (H.fibre (families a.1) a.2)))
          code (framed _) b)
        ((HilbertParameterCode.ofMovingPivot U emb mono chart v nz geom).localCode a)
  test : ∀ x z : Fin n → L, Query.holds (id : K → K) orbit (Sum.elim x z) ↔
    ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
      hilbertConeTransport (hilbertFrameCode code) A x z
  legal : ∀ s, Query.holds (id : K → K) valid (code s)
  classify : ∀ (y z : markedPoints q L) (e : (Fin r → L) ≃ₗ[L] (Fin r → L)),
    hilbertPush (fun v => e v) (cones y) = cones z → y = z

theorem HilbertEmbeddedCones.interpret {K L : Type} [Field K] [NumberField K]
    [Algebra K ℂ] [Encodable K] [DecidableEq K] [Field L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D) :
    Nonempty (HilbertChartInterpretation U p q (H.maps U p families) id valid orbit D L) := by
  letI := w.immersed
  letI := w.chartsMono
  let param := HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom
  have image := HilbertParameterCode.immersedImage U w.emb w.mono w.chart w.v w.nz
    w.geom w.support w.unit w.meet
  let f := fun y => HilbertConeEncode.f (w.cones y) w.code (w.framed y)
  let act : ∀ y, HilbertFrameAction (id : K → K) orbit (f y) :=
    fun y => ⟨w.I,w.arity,w.cones y,w.admissible,w.code,
      HilbertConeEncode.rep (w.cones y) w.code (w.framed y),w.test⟩
  have dec := hilbertDecodedFrames H u U p families α field rep valid orbit D ok
    param image (fun _ => Fin r → L) f act w.graph
  choose frame graph using w.graph
  let y := fun a : hilbertChartPoints U p L => H.classify _ (H.fibre (families a.1) a.2)
  refine ⟨{
    encode := param.encode
    inj := param.injective
    image := image
    data := fun a => f (y a) (frame a)
    rel := graph
    W := Fin r → L
    groupW := inferInstance
    moduleW := inferInstance
    V := fun _ => Fin r → L
    groupV := fun _ => inferInstance
    moduleV := fun _ => inferInstance
    embed := f
    frames := fun _ => ⟨LinearEquiv.refl L _⟩
    change := fun z => (act z).change
    reflect := fun z => (act z).reflect
    forget := ?_
    complete := ?_
    evaluation := fun a => ⟨y a,frame a,rfl,(H.naturality (families a.1) a.2).symm⟩ }⟩
  · intro x z a b h
    exact hilbertSeparateCones (V := fun _ : markedPoints q L => Fin r → L)
      w.cones w.classify x z a b (congrArg Subtype.val (w.code.injective h))
  · intro z
    constructor
    · intro h
      obtain ⟨a,b,hb⟩ := dec ⟨z,h⟩
      exact ⟨y a,b,hb⟩
    · rintro ⟨x,a,rfl⟩
      exact w.legal ⟨_,w.framed x a⟩

#print axioms HilbertEmbeddedCones.interpret
end Q473Plus.Effect.Payload
