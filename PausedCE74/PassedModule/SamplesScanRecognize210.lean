import SamplesTransferChart209

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem scanRecognize210 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
      (∀ (M : Type) [Field M] [IsAlgClosed M] [Algebra K M],
        Nonempty (HilbertChartInterpretation U (F.π ≫ F.t) q
          (H.maps U (F.π ≫ F.t) families) id valid orbit (decodeAtlas1113 fallback i) M)) ∧
      ∃ g : F.X ⟶ Y, (∀ j, U.f j ≫ g = H.maps U (F.π ≫ F.t) families j) ∧
        g ≫ q = F.π ≫ F.t ∧ IsIso g := by
  obtain ⟨i,bound,hit,_⟩ := scanSharedOrbit207 α field rep valid orbit fallback D semantic
  let C := decodeAtlas1113 fallback i
  let p := F.π ≫ F.t
  have spec := scanOrbit1113_spec (fieldDecision decideAtlas α field rep) 1 valid orbit
    (decodeAtlas1113 fallback) (Encodable.encode D + 1)
  rw [hit] at spec
  have ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true :=
    (fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
      (Query.orbitSentence 1 valid orbit D)).mpr semantic
  have interp : ∀ (M : Type) [Field M] [IsAlgClosed M] [Algebra K M],
      Nonempty (HilbertChartInterpretation U p q (H.maps U p families) id valid orbit C M) := by
    intro M _ _ _
    obtain ⟨e⟩ := embedded M
    obtain ⟨w⟩ := HilbertEmbeddedCones.interpret H u U p families r valid orbit D α field rep ok e
    have correct := fieldDecision_correct (Ω := M) decideAtlas α field rep decideAtlas_correct
    exact transferChart209 U p q (H.maps U p families) valid orbit D C
      ((correct (Query.orbitSentence 1 valid orbit D)).mp ok)
      ((correct (Query.orbitSentence 1 valid orbit C)).mp spec.2.1) w
  refine ⟨i,bound,hit,interp,?_⟩
  exact recognize_hilbert_atlas U p q refs (H.maps U p families)
    (H.maps_base U p families) id 1 (fieldDecision decideAtlas α field rep)
    (fun M _ _ _ => fieldDecision_correct (Ω := M) decideAtlas α field rep decideAtlas_correct)
    valid orbit C spec.2.1 interp

#print axioms scanRecognize210
end Q473Plus.Effect.Payload
