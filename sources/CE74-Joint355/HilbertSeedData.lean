import HilbertGlobalEval
import HilbertGlobalOrbit
import HilbertGlobalFrame
import HilbertGlobalInverse
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
structure HilbertSeedData {K L : Type} [Field K] [Field L] [Algebra K L]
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
  param : HilbertParameterCode U p L D.1
  image : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → ∃ y, param.encode y = x
  g : X ⟶ Y
  restrict : ∀ i, U.f i ≫ g = H.maps U p families i
  base : g ≫ q = p
  seed : ∀ (x : markedPoints p L),
      ∃ b : V (pullback u (x.val ≫ g)) ≃ₗ[L] (Fin r → L),
      Joint.relation D.2.2.2 (id : K → K)
        (encode _ (pullback.fst u (x.val ≫ g)) (pullback.snd u (x.val ≫ g)) b)
        (param.encode x)
  [fd : ∀ y : markedPoints q L, FiniteDimensional L (V (pullback u y.val))]
  dim : ∀ y : markedPoints q L, Module.finrank L (V (pullback u y.val)) = r
  action : ∀ y : markedPoints q L, HilbertFrameAction (id : K → K) orbit
      (encode _ (pullback.fst u y.val) (pullback.snd u y.val))
  stable : ∀ (x : markedPoints p L) z t,
    Joint.relation D.2.2.2 (id : K → K) z (param.encode x) →
    Query.holds (id : K → K) orbit (Sum.elim z t) →
    Joint.relation D.2.2.2 (id : K → K) t (param.encode x)
  point : {z : Fin n → L // Query.holds (id : K → K) valid z} → markedPoints q L
  basis : ∀ z, V (pullback u (point z).val) ≃ₗ[L] (Fin r → L)
  roundtrip : ∀ z, encode _ (pullback.fst u (point z).val) (pullback.snd u (point z).val) (basis z) = z.val
  legal : ∀ (y : markedPoints q L) a, Query.holds (id : K → K) valid
    (encode _ (pullback.fst u y.val) (pullback.snd u y.val) a)
  forget : ∀ (y y' : markedPoints q L) a b,
    encode _ (pullback.fst u y.val) (pullback.snd u y.val) a =
    encode _ (pullback.fst u y'.val) (pullback.snd u y'.val) b → y = y'

theorem HilbertSeedData.globalData {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertSeedData (L := L) H u U p families r valid orbit D) :
    Nonempty (HilbertGlobalData (L := L) H u U p families r valid orbit D) := by
  letI := w.ag
  letI := w.mod
  letI := w.fd
  obtain ⟨decode,sound,realize⟩ := H.globalInverse u valid orbit w.V
    (fun y => w.encode _ (pullback.fst u y.val) (pullback.snd u y.val))
    w.action w.point w.basis w.roundtrip w.legal w.forget
  refine ⟨{
    V := w.V
    ag := w.ag
    mod := w.mod
    sections := w.sections
    encode := w.encode
    invariant := w.invariant
    frame := H.chartFrameOfDimension u U p families w.V w.sections w.dim
    param := w.param
    image := w.image
    relation := ?_
    fd := w.fd
    dim := w.dim
    action := w.action
    decode := decode
    sound := sound
    realize := realize }⟩
  intro a z hz
  let x := chartImage U p a
  have hx : x.val ≫ w.g = z.val := by
    change (a.2.val ≫ U.f a.1) ≫ w.g = z.val
    rw [Category.assoc, w.restrict, hz]
  rw [← hx]
  let y : markedPoints q L := ⟨x.val ≫ w.g, by rw [Category.assoc, w.base]; exact x.property⟩
  exact (w.action y).allFrameRelations
    (fun z => Joint.relation D.2.2.2 (id : K → K) z (w.param.encode x))
    (w.seed x) (w.stable x)

end Q473Plus.Effect.Payload

