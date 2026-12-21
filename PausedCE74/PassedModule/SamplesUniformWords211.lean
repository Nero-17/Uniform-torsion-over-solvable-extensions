import SamplesScanRecognize210

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem scanUniformWords211 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] (F : GeometricFamily K)
    (U : F.X.OpenCover.{0}) [IsIntegral F.X] [IsSeparated (F.π ≫ F.t)]
    [QuasiCompact (F.π ≫ F.t)] [LocallyOfFiniteType (F.π ≫ F.t)]
    {Y E : Scheme.{0}} [IsIntegral Y] {q : Y ⟶ Spec (.of K)}
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (H : FineHilbertRepresentation q) (u : E ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ F.π ≫ F.t))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    [Encodable (PresentationCode K n)] (fallback D : PresentationCode K n)
    (semantic : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D)
      (Empty.elim : Empty → ℂ))
    (embedded : ∀ (M : Type) [Field M] [IsAlgClosed M] [Algebra K M],
      Nonempty (HilbertEmbeddedCones (L := M) H u U (F.π ≫ F.t) families r valid orbit D)) :
    ∃ i, i ≤ Encodable.encode D ∧
      scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 fallback) (Encodable.encode D + 1) = Option.some i ∧
      ∃ g : F.X ⟶ Y, (∀ j, U.f j ≫ g = H.maps U (F.π ≫ F.t) families j) ∧
        g ≫ q = F.π ≫ F.t ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
    let D := decodeAtlas1113 fallback i
    ∃ (point : AllFibrePoints189 F ↪ markedPoints (F.π ≫ F.t) L)
      (w : HilbertChartInterpretation U (F.π ≫ F.t) q
        (H.maps U (F.π ≫ F.t) families) id valid orbit D L)
      (code : AllFibrePoints189 F → Fin n → L),
      (∀ x, (point x).val = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ x.2.val) ∧
      (∀ x, Joint.relation D.2.2.2 (id : K → K) (code x) (w.encode (point x))) ∧
      (∀ x y, ∀ z t : Fin n → L,
        Joint.relation D.2.2.2 (id : K → K) z (w.encode (point x)) →
        Joint.relation D.2.2.2 (id : K → K) t (w.encode (point y)) →
        (Query.holds (id : K → K) orbit (Sum.elim z t) ↔ x = y)) ∧
      ∀ j : ℕ, ∀ xs ys : Fin j → AllFibrePoints189 F, ∀ zs ts : Fin j → Fin n → L,
        (∀ a, Joint.relation D.2.2.2 (id : K → K) (zs a) (w.encode (point (xs a)))) →
        (∀ a, Joint.relation D.2.2.2 (id : K → K) (ts a) (w.encode (point (ys a)))) →
        ((∀ a, Query.holds (id : K → K) orbit (Sum.elim (zs a) (ts a))) ↔ xs = ys) := by
  classical
  obtain ⟨i,bound,hit,interp,g,hg,base,iso⟩ :=
    scanRecognize210 F U refs H u families α field rep r valid orbit fallback D semantic embedded
  refine ⟨i,bound,hit,g,hg,base,iso,?_⟩
  intro L _ _ _
  let p := F.π ≫ F.t
  have spec := scanOrbit1113_spec (fieldDecision decideAtlas α field rep) 1 valid orbit
    (decodeAtlas1113 fallback) (Encodable.encode D + 1)
  rw [hit] at spec
  have ok := spec.2.1
  obtain ⟨w⟩ := interp L
  let C := decodeAtlas1113 fallback i
  have correct := fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct
  have check := (Query.orbitSentence_spec (id : K → K) 1 valid orbit C
    (Empty.elim : Empty → L)).mp ((correct _).mp ok)
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have self : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
    have eq : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := by
      ext x
      rfl
    rw [eq,Spec.map_id]
  let rational : AllFibrePoints189 F → markedPoints p K := fun x =>
    ⟨x.2.val, by
      dsimp only [p]
      rw [← Category.assoc,x.2.property.1,x.1.property.1,self]⟩
  let extend : AllFibrePoints189 F → markedPoints p L := fun x =>
    ⟨f ≫ (rational x).val, by rw [Category.assoc,(rational x).property,self,Category.comp_id]⟩
  have inj : Function.Injective extend := by
    intro a b h
    have eq := markedReflect195 (L := L) (rational a) (rational b) (congrArg Subtype.val h)
    have he : a.2.val = b.2.val := congrArg Subtype.val eq
    rcases a with ⟨a,x⟩
    rcases b with ⟨b,y⟩
    change x.val = y.val at he
    have ab : a = b := Subtype.ext (x.property.1.symm.trans
      ((congrArg (fun z => z ≫ F.π) he).trans y.property.1))
    cases ab
    have xy : x = y := Subtype.ext he
    cases xy
    rfl
  choose lift hl using fun x => hilbert_chart_surjective U p L (extend x)
  have rel (x) : Joint.relation C.2.2.2 (id : K → K) (w.data (lift x)) (w.encode (extend x)) := by
    have hx := w.rel (lift x)
    rw [hl x] at hx
    exact hx
  have test (x y) (z t : Fin n → L)
      (hz : Joint.relation C.2.2.2 (id : K → K) z (w.encode (extend x)))
      (ht : Joint.relation C.2.2.2 (id : K → K) t (w.encode (extend y))) :
      Query.holds (id : K → K) orbit (Sum.elim z t) ↔ x = y := by
    constructor
    · intro h
      exact inj (w.inj (check.single _ _ _ (check.transport _ _ _ hz h) ht))
    · rintro rfl
      exact check.fiber _ _ _ hz ht
  refine ⟨⟨extend,inj⟩,w,fun x => w.data (lift x),fun _ => rfl,rel,test,?_⟩
  intro j xs ys zs ts hz ht
  constructor
  · intro h
    funext a
    exact (test _ _ _ _ (hz a) (ht a)).mp (h a)
  · rintro rfl a
    exact (test _ _ _ _ (hz a) (ht a)).mpr rfl

#print axioms scanUniformWords211
end Q473Plus.Effect.Payload

