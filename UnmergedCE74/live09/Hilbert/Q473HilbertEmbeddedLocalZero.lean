import Q473HilbertAtlasOverlapGlue
import Q473HilbertEmbeddedToChart
import Q473HilbertConesBijective
import Q473HilbertConesGeometric
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_embedded_local_zero473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y E : Scheme.{0}} [IsReduced X] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (V : Y.OpenCover.{0}) (localZero : ∀ i, V.X i ⟶ Z)
    (eqZero : ∀ i, localZero i ≫ u = V.f i)
    (agree : ∀ i j, pullback.fst (V.f i) (V.f j) ≫ localZero i =
      pullback.snd (V.f i) (V.f j) ≫ localZero j) (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    {v : E ⟶ X} {r : ℕ}
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames v U F K n r orbit)
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      g ≫ q = p ∧ Function.Bijective g ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g) := by
  obtain ⟨zero, ⟨hzLocal, _⟩, _⟩ :=
    hilbert_glue_over V q (u ≫ q) localZero agree (fun i => by
      rw [← Category.assoc, eqZero])
  have hz : zero ≫ u = 𝟙 Y := by
    apply V.hom_ext
    intro i
    rw [← Category.assoc, hzLocal, eqZero, Category.comp_id]
  have glued := atlasOverlapGlue473 U p q (H.maps U p families)
    (H.maps_base U p families) data
  have assembled : ∃! g : X ⟶ Y,
      (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p := by
    apply glued
    intro F _ _ i j z horbit
    let C := classes F
    let a := z ≫ pullback.fst (U.f i) (U.f j)
    let b := z ≫ pullback.snd (U.f i) (U.f j)
    exact (C.localClass i a).symm.trans
      ((C.reflectPoint ⟨_, C.legal i a⟩ ⟨_, C.legal j b⟩ horbit).trans (C.localClass j b))
  obtain ⟨g, ⟨hg,hp⟩, uniq⟩ := assembled
  have chartsData : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartCones (L := L) H u U p families ambient valid orbit D) := by
    intro L _ _ _
    obtain ⟨w⟩ := embedded L
    exact ⟨embeddedToChart473 H u U p families ambient valid orbit D w g hg hp zero hz⟩
  exact ⟨g, ⟨hg, hp,
    hilbert_chart_cones_bijective U p q H u families α field rep valid orbit D ok ambient chartsData g hg hp,
    hilbert_chart_cones_geometric_bijective U p q H u families α field rep valid orbit D ok ambient chartsData g hg hp⟩,
    fun h hh => uniq h ⟨hh.1, hh.2.1⟩⟩

end Q473Plus.Effect.Payload


