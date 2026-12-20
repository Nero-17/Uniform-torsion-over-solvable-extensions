import Q473Hilbert1113
import HilbertSmoothClassified
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_scan_cones_iso1113 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (codes : ℕ → PresentationCode K n) (k i : ℕ) (hit : scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit codes k = Option.some i)
    (ambient : ℕ) (chartsData : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartCones (L := L) H u U p families ambient valid orbit (codes i)))
    : ∃ g : X ⟶ Y, (∀ j, U.f j ≫ g = H.maps U p families j) ∧ g ≫ q = p ∧ IsIso g := by
  have spec := scanOrbit1113_spec (fieldDecision decideAtlas α field rep) 1 valid orbit codes k
  rw [hit] at spec
  have ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (codes i) = true :=
    spec.2.1
  refine recognize_hilbert_atlas U p q refs (H.maps U p families)
    (H.maps_base U p families) id 1 (fieldDecision decideAtlas α field rep)
    (fun L _ _ _ => fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct)
    valid orbit (codes i) ok ?_
  intro L _ _ _
  obtain ⟨cones⟩ := chartsData L
  obtain ⟨w⟩ := HilbertChartCones.scoped H u U p families ambient valid orbit (codes i) α field rep ok cones
  letI := w.ag
  letI := w.mod
  letI := w.fd
  exact H.realInterp u U p families id valid orbit (codes i) w.V w.sections w.encode w.invariant
    w.frame w.localCode w.overlap w.cover w.graph w.dim w.action w.decode w.sound w.realize

end Q473Plus.Effect.Payload

