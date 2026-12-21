import Q473HilbertReachedFrames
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
theorem HilbertEmbeddedCones.exhaust473 (s : {s // w.admissible s}) :
    w.reached473 s.val := by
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
  obtain ⟨a,b,hb⟩ := dec ⟨w.code s,w.legal s⟩
  refine ⟨H.classify _ (H.fibre (families a.1) a.2), b, ?_⟩
  exact congrArg (fun t : {t // w.admissible t} => t.val) (w.code.injective hb)

include ok in
theorem HilbertEmbeddedCones.reachedTest473 (x z : Fin n → L) :
    Query.holds (id : K → K) orbit (Sum.elim x z) ↔
    ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
      hilbertConeTransport (hilbertFrameCode w.reachedCode473) A x z := by
  have eq : hilbertFrameCode w.code = hilbertFrameCode w.reachedCode473 := by
    funext v s
    apply propext
    constructor
    · rintro ⟨hs, he⟩
      exact ⟨w.exhaust473 α field rep ok ⟨s,hs⟩, he⟩
    · rintro ⟨hs, he⟩
      exact ⟨w.reached_admissible473 s hs, he⟩
  rw [w.test x z, eq]

include ok in
theorem HilbertEmbeddedCones.reachedRange473 :
    Set.range w.reachedCode473 = Set.range w.code := by
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨⟨s.val,w.reached_admissible473 _ s.property⟩,rfl⟩
  · rintro ⟨s,rfl⟩
    exact ⟨⟨s.val,w.exhaust473 α field rep ok s⟩,rfl⟩

#print axioms HilbertEmbeddedCones.reachedTest473
end
end Q473Plus.Effect.Payload
