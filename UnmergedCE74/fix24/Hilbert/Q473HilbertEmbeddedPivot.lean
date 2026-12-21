import Q473HilbertPivotCompat473
import Q473HilbertOrbitOverlap
import Q473HilbertEmbeddedToChart
import Q473HilbertConesBijective
import Q473HilbertConesGeometric
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem embeddedChartPivot473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (g : X ⟶ Y) (restrict : ∀ j, U.f j ≫ g = H.maps U p families j)
    (base : g ≫ q = p) (zero : Y ⟶ E) (hz : zero ≫ u = 𝟙 Y) :
    ∃ c : HilbertChartCones (L := L) H u U p families r valid orbit D,
      c.g = g ∧ ∀ (x : markedPoints p L) (j k : Fin D.1) (z : Fin D.1 → L),
        c.v x j ≠ 0 →
        HilbertParameterCode.pivotPoint K k z ≫ c.chart k = x.val ≫ c.emb →
        c.v x k ≠ 0 ∧
        HilbertParameterCode.pivotPoint K k
          (HilbertParameterCode.PivotCompat473.pivotTransition k
            (HilbertParameterCode.PivotCompat473.pivotTransition j (c.v x))) ≫ c.chart k =
          HilbertParameterCode.pivotPoint K j (c.v x) ≫ c.chart j := by
  let c := embeddedToChart473 H u U p families r valid orbit D w g restrict base zero hz
  refine ⟨c, rfl, ?_⟩
  intro x j k z hj hz'
  have hk := c.support x k z hz'
  refine ⟨hk, ?_⟩
  rw [HilbertParameterCode.PivotCompat473.pivotTransition_eval (K := K) j k (c.v x) hj hk,
      c.geom x k hk, c.geom x j hj]

theorem hilbert_embedded_pivot_glued473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y E : Scheme.{0}} [IsReduced X] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (zero : Y ⟶ Z) (hz : zero ≫ u = 𝟙 Y) (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    {v : E ⟶ X} {r : ℕ}
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames v U F K n r orbit)
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      g ≫ q = p ∧ Function.Bijective g ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g) := by
  have compat := hilbert_orbit_overlap473 p q H families data valid classes
  obtain ⟨g, ⟨hg,hp⟩, uniq⟩ := hilbert_glue_over U p q (H.maps U p families)
    compat (H.maps_base U p families)
  have chartsData : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartCones (L := L) H u U p families ambient valid orbit D) := by
    intro L _ _ _
    obtain ⟨w⟩ := embedded L
    obtain ⟨c, _, _⟩ := embeddedChartPivot473 H u U p families ambient valid orbit D w g hg hp zero hz
    exact ⟨c⟩
  exact ⟨g, ⟨hg, hp,
    hilbert_chart_cones_bijective U p q H u families α field rep valid orbit D ok ambient chartsData g hg hp,
    hilbert_chart_cones_geometric_bijective U p q H u families α field rep valid orbit D ok ambient chartsData g hg hp⟩,
    fun h hh => uniq h ⟨hh.1, hh.2.1⟩⟩

end Q473Plus.Effect.Payload



