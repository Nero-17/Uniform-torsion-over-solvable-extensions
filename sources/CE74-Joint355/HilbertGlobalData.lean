import HilbertScopedFamily
import HilbertParameterCode
import HilbertUniversalEval
import HilbertRealInterp
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
structure HilbertGlobalData {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) where
  V : Scheme.{0} → Type
  [ag : ∀ T, AddCommGroup (V T)]
  [mod : ∀ T, Module L (V T)]
  sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T)
  encode : ∀ T : Scheme.{0}, (T ⟶ E) → (T ⟶ Spec (.of L)) →
      (V T ≃ₗ[L] (Fin r → L)) → Fin n → L
  invariant : ∀ {T T' : Scheme.{0}} (e : T ≅ T') (s : T' ⟶ E)
      (t : T' ⟶ Spec (.of L)) (b : V T ≃ₗ[L] (Fin r → L)),
      encode T' s t ((sections e).trans b) = encode T (e.hom ≫ s) (e.hom ≫ t) b
  frame : ∀ a : hilbertChartPoints U p L,
      V (pullback (pullback.snd u (H.maps U p families a.1)) a.2.val) ≃ₗ[L] (Fin r → L)
  param : HilbertParameterCode U p L D.1
  image : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → ∃ y, param.encode y = x
  relation : ∀ (a : hilbertChartPoints U p L) (y : markedPoints q L),
      a.2.val ≫ H.maps U p families a.1 = y.val →
      ∀ b : V (pullback u y.val) ≃ₗ[L] (Fin r → L),
      Joint.relation D.2.2.2 (id : K → K)
        (encode _ (pullback.fst u y.val) (pullback.snd u y.val) b) (param.localCode a)
  [fd : ∀ y : markedPoints q L, FiniteDimensional L (V (pullback u y.val))]
  dim : ∀ y : markedPoints q L, Module.finrank L (V (pullback u y.val)) = r
  action : ∀ y : markedPoints q L, HilbertFrameAction (id : K → K) orbit
      (encode _ (pullback.fst u y.val) (pullback.snd u y.val))
  decode : {z : Fin n → L // Query.holds (id : K → K) valid z} →
      H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  sound : ∀ (y : markedPoints q L) (a : V (pullback u y.val) ≃ₗ[L] (Fin r → L)),
      ∃ h : Query.holds (id : K → K) valid (encode _ (pullback.fst u y.val) (pullback.snd u y.val) a),
        H.classify _ (decode ⟨_, h⟩) = y
  realize : ∀ z : {z : Fin n → L // Query.holds (id : K → K) valid z},
      let y := H.classify _ (decode z)
      ∃ a, Query.holds (id : K → K) orbit (Sum.elim
        (encode _ (pullback.fst u y.val) (pullback.snd u y.val) a) z.val)

theorem HilbertGlobalData.scoped {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertGlobalData (L := L) H u U p families r valid orbit D) :
    Nonempty (HilbertScopedFamily (L := L) H u U p families r valid orbit D) := by
  letI := w.ag
  letI := w.mod
  letI := w.fd
  refine ⟨{
    V := w.V
    ag := w.ag
    mod := w.mod
    sections := w.sections
    encode := w.encode
    invariant := w.invariant
    frame := w.frame
    localCode := w.param.localCode
    overlap := w.param.overlap
    cover := w.param.cover w.image
    graph := ?_
    fd := w.fd
    dim := w.dim
    action := w.action
    decode := w.decode
    sound := w.sound
    realize := w.realize }⟩
  intro a
  obtain ⟨y,b,eq,hy⟩ := H.universalEvaluation u U p families w.V w.sections w.encode
    w.invariant w.frame a
  rw [← eq]
  exact w.relation a y hy b

end Q473Plus.Effect.Payload

