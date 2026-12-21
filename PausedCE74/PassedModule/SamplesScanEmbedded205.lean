import SamplesConeWords204
import Q473HilbertConesUnique
import Q473HilbertEmbeddedToChart

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem scanEmbeddedAtlas205 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] (F : GeometricFamily K)
    (U : F.X.OpenCover.{0}) [IsIntegral F.X] [IsSeparated (F.π ≫ F.t)]
    [QuasiCompact (F.π ≫ F.t)] [LocallyOfFiniteType (F.π ≫ F.t)]
    {Y E : Scheme.{0}} [IsIntegral Y] {q : Y ⟶ Spec (.of K)}
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (H : FineHilbertRepresentation q) (u : E ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ F.π ≫ F.t))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    [Encodable (PresentationCode K n)] (fallback : PresentationCode K n)
    (k i : ℕ)
    (hit : scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
      (decodeAtlas1113 fallback) k = Option.some i)
    (embedded : ∀ (M : Type) [Field M] [IsAlgClosed M] [Algebra K M],
      Nonempty (HilbertEmbeddedCones (L := M) H u U (F.π ≫ F.t) families r valid orbit
        (decodeAtlas1113 fallback i))) :
    let D := decodeAtlas1113 fallback i
    Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true ∧
    ∃ g : F.X ⟶ Y, (∀ j, U.f j ≫ g = H.maps U (F.π ≫ F.t) families j) ∧
      g ≫ q = F.π ≫ F.t ∧ IsIso g ∧
      ∀ (zero : Y ⟶ E), zero ≫ u = 𝟙 Y →
        ∀ (M : Type) [Field M] [IsAlgClosed M] [Algebra K M],
          ∃ c : HilbertChartCones (L := M) H u U (F.π ≫ F.t) families r valid orbit D,
            c.g = g ∧ c.zero = zero := by
  let D := decodeAtlas1113 fallback i
  let p := F.π ≫ F.t
  have spec := scanOrbit1113_spec (fieldDecision decideAtlas α field rep) 1 valid orbit
    (decodeAtlas1113 fallback) k
  rw [hit] at spec
  have ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true :=
    spec.2.1
  have interp : ∀ (M : Type) [Field M] [IsAlgClosed M] [Algebra K M],
      Nonempty (HilbertChartInterpretation U p q (H.maps U p families) id valid orbit D M) := by
    intro M _ _ _
    obtain ⟨w⟩ := embedded M
    exact HilbertEmbeddedCones.interpret H u U p families r valid orbit D α field rep ok w
  obtain ⟨g,hg,base,iso⟩ := recognize_hilbert_atlas U p q refs (H.maps U p families)
    (H.maps_base U p families) id 1 (fieldDecision decideAtlas α field rep)
    (fun M _ _ _ => fieldDecision_correct (Ω := M) decideAtlas α field rep decideAtlas_correct)
    valid orbit D ok interp
  refine ⟨ok,g,hg,base,iso,?_⟩
  intro zero hz M _ _ _
  obtain ⟨w⟩ := embedded M
  exact ⟨embeddedToChart473 H u U p families r valid orbit D w g hg base zero hz,rfl,rfl⟩

#print axioms scanEmbeddedAtlas205
end Q473Plus.Effect.Payload
