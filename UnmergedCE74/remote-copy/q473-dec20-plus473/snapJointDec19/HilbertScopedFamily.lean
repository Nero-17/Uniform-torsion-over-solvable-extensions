import CommonScoped
import HilbertRealInterp
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
structure HilbertScopedFamily {K L : Type} [Field K] [Field L] [Algebra K L]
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
  localCode : hilbertChartPoints U p L → Fin D.1 → L
  overlap : ∀ a b, localCode a = localCode b ↔ a.2.val ≫ U.f a.1 = b.2.val ≫ U.f b.1
  cover : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → ∃ a, localCode a = x
  graph : ∀ a : hilbertChartPoints U p L, Joint.relation D.2.2.2 (id : K → K)
      (encode _ (pullback.fst (pullback.snd u (H.maps U p families a.1)) a.2.val ≫
        pullback.fst u (H.maps U p families a.1))
        (pullback.snd (pullback.snd u (H.maps U p families a.1)) a.2.val) (frame a)) (localCode a)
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

theorem hilbert_scoped_family_count {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
      Nonempty (HilbertScopedFamily (L := L) H u U p families ambient valid orbit D))
    [Fintype U.I₀] {r : U.I₀ → ℕ}
    (E : ∀ i, List (Formula K (Fin (r i))))
    (charts : ∀ i, U.X i ≅ Spec (.of (affineEquations (E i))))
    (base : ∀ i, (charts i).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K (affineEquations (E i)))) = U.f i ≫ p)
    (degree : ℕ)
    (solvers : primeSolverReference) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {M : Type} [Field M] [Algebra ℂ M]
      (ι : K →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' hilbertEquations (E i)) M),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (data : ∀ (d : Ranked K) (m : ℕ),
      AtlasLocal d → (∃ A : CommRingCat.{0}, Nonempty (d.family.B ≅ Spec A)) →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → Ranked.ChildTags.HitPowerData d) :
    ∃ b : U.I₀ → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (E i)) e) (b i e)) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        Finite (markedPoints q L) ∧ Nat.card (markedPoints q L) ≤ degreeMaximum degree (fun e => ∑ i, b i e) := by
  refine scoped_hit_count U p q refs (H.maps U p families) (H.maps_base U p families)
    α field rep valid orbit D ok ?_ E charts base degree solvers ext geometry gt ref data
  intro L _ _ _
  obtain ⟨w⟩ := chartsData L
  letI := w.ag
  letI := w.mod
  letI := w.fd
  exact H.realInterp u U p families id valid orbit D w.V w.sections w.encode w.invariant
    w.frame w.localCode w.overlap w.cover w.graph w.dim w.action w.decode w.sound w.realize

#print axioms hilbert_scoped_family_count
end Q473Plus.Effect.Payload
