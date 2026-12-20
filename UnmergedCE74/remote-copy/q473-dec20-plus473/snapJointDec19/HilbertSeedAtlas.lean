import HilbertChartSeed
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
structure HilbertSeedAtlas {K L : Type} [Field K] [Field L] [Algebra K L]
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
  [fd : ∀ y : markedPoints q L, FiniteDimensional L (V (pullback u y.val))]
  dim : ∀ y : markedPoints q L, Module.finrank L (V (pullback u y.val)) = r
  graph : ∀ a : hilbertChartPoints U p L,
      Joint.relation D.2.2.2 (id : K → K)
        (encode _ (pullback.fst (pullback.snd u (H.maps U p families a.1)) a.2.val ≫
            pullback.fst u (H.maps U p families a.1))
            (pullback.snd (pullback.snd u (H.maps U p families a.1)) a.2.val)
            (H.chartFrameOfDimension u U p families V sections dim a))
        (param.localCode a)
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

theorem HilbertSeedAtlas.seedData {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertSeedAtlas (L := L) H u U p families r valid orbit D) :
    Nonempty (HilbertSeedData (L := L) H u U p families r valid orbit D) := by
  letI := w.ag
  letI := w.mod
  letI := w.fd
  exact ⟨{
    V := w.V
    ag := w.ag
    mod := w.mod
    sections := w.sections
    encode := w.encode
    invariant := w.invariant
    param := w.param
    image := w.image
    g := w.g
    restrict := w.restrict
    base := w.base
    seed := H.chartSeed u U p families D w.V w.sections w.encode w.invariant
      w.param w.g w.restrict (H.chartFrameOfDimension u U p families w.V w.sections w.dim) w.graph
    fd := w.fd
    dim := w.dim
    action := w.action
    stable := w.stable
    point := w.point
    basis := w.basis
    roundtrip := w.roundtrip
    legal := w.legal
    forget := w.forget }⟩

end Q473Plus.Effect.Payload
