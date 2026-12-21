import Q473HilbertScanCones
import Q473HilbertOrbitCones
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_scan_orbit_unique473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y E : Scheme.{0}} [IsIntegral X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [Smooth q] (refs : SchemeCitations) [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (codes : ℕ → PresentationCode K n) (k i : ℕ) (hit : scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit codes k = Option.some i)
    (ambient : ℕ) (chartsData : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartCones (L := L) H u U p families ambient valid orbit (codes i)))
    {v : E ⟶ X} {r : ℕ}
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames v U F K n r orbit)
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      g ≫ q = p ∧ IsIso g ∧ Function.Bijective g ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g) := by
  have spec := scanOrbit1113_spec (fieldDecision decideAtlas α field rep) 1 valid orbit codes k
  rw [hit] at spec
  obtain ⟨g, hg, hp, iso⟩ := hilbert_scan_cones_iso1113 U p q refs H u families α field rep
    valid orbit codes k i hit ambient chartsData
  obtain ⟨h, ⟨hh, hq, bij, geo⟩, uniq⟩ := hilbert_orbit_cones_glued473 U p q H u families
    α field rep valid orbit (codes i) spec.2.1 ambient chartsData data classes
  have eq : g = h := by
    apply U.hom_ext
    intro j
    exact (hg j).trans (hh j).symm
  subst g
  exact ⟨h, ⟨hh, hq, iso, bij, geo⟩, fun t ht =>
    uniq t ⟨ht.1, ht.2.1, ht.2.2.2⟩⟩

end Q473Plus.Effect.Payload
