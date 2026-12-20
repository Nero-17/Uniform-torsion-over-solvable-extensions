import HilbertSeedAtlas
import HilbertForgetCones
import HilbertDecodedFrames
import HilbertSeedCount
import HilbertFieldStable
import HilbertImmersedImage
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
structure HilbertSharedAtlas {K L : Type} [Field K] [Field L] [Algebra K L]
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
  [fd : ∀ y : markedPoints q L, FiniteDimensional L (V (pullback u y.val))]
  dim : ∀ y : markedPoints q L, Module.finrank L (V (pullback u y.val)) = r
  graph : ∀ a : hilbertChartPoints U p L,
      Joint.relation D.2.2.2 (id : K → K)
        (encode _ (pullback.fst (pullback.snd u (H.maps U p families a.1)) a.2.val ≫
            pullback.fst u (H.maps U p families a.1))
            (pullback.snd (pullback.snd u (H.maps U p families a.1)) a.2.val)
            (H.chartFrameOfDimension u U p families V sections dim a))
        ((HilbertParameterCode.ofMovingPivot U emb mono chart v nz geom).localCode a)
  I : Type
  arity : I → Type
  cones : ∀ y : markedPoints q L, ∀ i, Set (arity i → V (pullback u y.val))
  admissible : (∀ i, Set (arity i → Fin r → L)) → Prop
  code : {s // admissible s} ↪ (Fin n → L)
  rep : ∀ (y : markedPoints q L) (a : V (pullback u y.val) ≃ₗ[L] (Fin r → L)),
    hilbertFrameCode code (encode _ (pullback.fst u y.val) (pullback.snd u y.val) a)
      (hilbertPush (fun v => a v) (cones y))
  test : ∀ x z : Fin n → L, Query.holds (id : K → K) orbit (Sum.elim x z) ↔
    ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
      hilbertConeTransport (hilbertFrameCode code) A x z
  legal : ∀ s, Query.holds (id : K → K) valid (code s)
  recover : {s // admissible s} → H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  correct : ∀ (y : markedPoints q L) (a : V (pullback u y.val) ≃ₗ[L] (Fin r → L))
    (h : admissible (hilbertPush (fun v => a v) (cones y))),
    recover ⟨hilbertPush (fun v => a v) (cones y), h⟩ =
      (H.classify (Spec.map (CommRingCat.ofHom (algebraMap K L)))).symm y

theorem hilbert_shared_family_count {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (chartsData : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertSharedAtlas (L := L) H u U p families ambient valid orbit D))
    [Fintype U.I₀] [∀ i, IsAffine (U.X i)]
    (degree : ℕ)
    (solvers : primeSolverReference) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {M : Type} [Field M] [Algebra ℂ M]
      (ι : K →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' hilbertEquations (hilbertChartEquations U p i)) M),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (data : ∀ (d : Ranked K) (m : ℕ),
      AtlasLocal d → (∃ A : CommRingCat.{0}, Nonempty (d.family.B ≅ Spec A)) →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → Ranked.ChildTags.DominantModelData d) :
    ∃ b : U.I₀ → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (hilbertChartEquations U p i)) e) (b i e)) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        Finite (markedPoints q L) ∧ Nat.card (markedPoints q L) ≤ degreeMaximum degree (fun e => ∑ i, b i e) := by
  refine hilbert_seed_family_count U p q refs H u families α field rep valid orbit D ok
    ambient ?_ degree solvers ext geometry gt ref data
  intro L _ _ _
  obtain ⟨w⟩ := chartsData L
  letI := w.ag
  letI := w.mod
  letI := w.fd
  letI := w.immersed
  letI := w.chartsMono
  let c := HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom
  have image := HilbertParameterCode.immersedImage U w.emb w.mono w.chart w.v w.nz
    w.geom w.support w.unit w.meet
  let enc := fun y : markedPoints q L => w.encode _ (pullback.fst u y.val) (pullback.snd u y.val)
  let act := fun y : markedPoints q L =>
    (show HilbertFrameAction (id : K → K) orbit (enc y) from
      ⟨w.I,w.arity,w.cones y,w.admissible,w.code,w.rep y,w.test⟩)
  have recovered := hilbertDecodedFrames H u U p families α field rep valid orbit D ok
    c image w.V enc act (by
      intro a
      obtain ⟨e,h₁,h₂⟩ := H.universalChartFibre u U p families a
      refine ⟨(w.sections e).trans (H.chartFrameOfDimension u U p families w.V w.sections w.dim a), ?_⟩
      unfold enc
      rw [w.invariant e, h₁, h₂]
      exact w.graph a)
  choose a b hb using recovered
  exact HilbertSeedAtlas.seedData H u U p families ambient valid orbit D {
    V := w.V
    ag := w.ag
    mod := w.mod
    sections := w.sections
    encode := w.encode
    invariant := w.invariant
    param := c
    image := HilbertParameterCode.immersedImage U w.emb w.mono w.chart w.v w.nz
      w.geom w.support w.unit w.meet
    g := w.g
    restrict := w.restrict
    base := w.base
    fd := w.fd
    dim := w.dim
    graph := w.graph
    action := act
    stable := fun x => hilbertFieldStable α field rep valid orbit D ok (c.encode x)
    point := fun z => H.classify _ (H.fibre (families (a z).1) (a z).2)
    basis := b
    roundtrip := hb
    legal := fun y t => by obtain ⟨h,e⟩ := w.rep y t; rw [← e]; exact w.legal _
    forget := hilbertForgetCones H (V := fun y => w.V (pullback u y.val)) w.cones enc w.code w.rep w.recover w.correct }

#print axioms hilbert_shared_family_count
end Q473Plus.Effect.Payload






