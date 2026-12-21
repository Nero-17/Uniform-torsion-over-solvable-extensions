import HilbertEmbeddedCones
import HilbertConeEncode
import HilbertSeparateCones
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
structure HilbertNormalizedCones473 {K L : Type} [Field K] [Field L] [Algebra K L]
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
  normalized : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x →
    ∃ (v : Fin D.1 → L) (j : Fin D.1), v j ≠ 0 ∧
      (∀ i, i < j → v i = 0) ∧ ∀ i, x i = v i / v j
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

def HilbertNormalizedCones473.toEmbedded {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} {H : FineHilbertRepresentation q}
    {u : E ⟶ Y} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)} {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}
    (w : HilbertNormalizedCones473 (L := L) H u U p families r valid orbit D) :
    HilbertEmbeddedCones (L := L) H u U p families r valid orbit D where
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
  unit := by
    intro x hx
    obtain ⟨v,j,hj,first,coord⟩ := w.normalized x hx
    refine ⟨j, (coord j).trans (div_self hj), ?_⟩
    intro i hi
    rw [coord, first i hi, zero_div]
  meet := w.meet
  I := w.I
  arity := w.arity
  cones := w.cones
  admissible := w.admissible
  code := w.code
  framed := w.framed
  graph := w.graph
  test := w.test
  legal := w.legal
  classify := w.classify
theorem HilbertNormalizedCones473.interpret {K L : Type} [Field K] [NumberField K]
    [Algebra K ℂ] [Encodable K] [DecidableEq K] [Field L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (w : HilbertNormalizedCones473 (L := L) H u U p families r valid orbit D) :
    Nonempty (HilbertChartInterpretation U p q (H.maps U p families) id valid orbit D L) := by
  exact HilbertEmbeddedCones.interpret H u U p families r valid orbit D α field rep ok w.toEmbedded

#print axioms HilbertNormalizedCones473.interpret
end Q473Plus.Effect.Payload
