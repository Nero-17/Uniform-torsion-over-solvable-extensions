import HilbertLocal
import Q473HilbertConesBijective
import Q473HilbertConesGeometric
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_cones_only_glued473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (chartsData : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartCones (L := L) H u U p families ambient valid orbit D)) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      g ≫ q = p ∧ Function.Bijective g ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g) := by
  have interp : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartInterpretation U p q (H.maps U p families) id valid orbit D L) := by
    intro L _ _ _
    obtain ⟨cones⟩ := chartsData L
    obtain ⟨w⟩ := HilbertChartCones.scoped H u U p families ambient valid orbit D α field rep ok cones
    letI := w.ag
    letI := w.mod
    letI := w.fd
    exact H.realInterp u U p families id valid orbit D w.V w.sections w.encode w.invariant
      w.frame w.localCode w.overlap w.cover w.graph w.dim w.action w.decode w.sound w.realize
  have tests : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertOrbitData U p q (H.maps U p families) L) := by
    intro L _ _ _
    obtain ⟨a⟩ := interp L
    letI := a.groupW
    letI := a.moduleW
    letI := a.groupV
    letI := a.moduleV
    obtain ⟨o⟩ := hilbert_frame_check U p q (H.maps U p families) id 1
      (fieldDecision decideAtlas α field rep)
      (fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct)
      valid orbit D ok a.encode a.inj a.image a.data a.rel (W := a.W) (V := a.V)
      a.embed a.frames a.change a.reflect a.forget a.complete a.evaluation
    exact ⟨o⟩
  have compat : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ H.maps U p families i =
      pullback.snd (U.f i) (U.f j) ≫ H.maps U p families j := by
    intro i j
    letI := hilbert_overlap_reduced U i j
    refine hilbertPointEquality q _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, H.maps_base, H.maps_base, ← Category.assoc,
        pullback.condition, Category.assoc]
    intro F _ _ x
    let a := x ≫ pullback.fst (U.f i) (U.f j)
    let b := x ≫ pullback.snd (U.f i) (U.f j)
    have e : a ≫ U.f i = b ≫ U.f j := by
      simp only [a,b,Category.assoc,pullback.condition]
    let r := a ≫ U.f i ≫ p
    letI := (Spec.preimage r).hom.toAlgebra
    have h : r = Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
      (Spec.map_preimage r).symm
    have h' : b ≫ U.f j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
      rw [← Category.assoc,← e,Category.assoc]
      exact h
    let c : hilbertChartPoints U p F := ⟨i,a,h⟩
    let d : hilbertChartPoints U p F := ⟨j,b,h'⟩
    obtain ⟨test⟩ := tests F
    have eq := (test.comparison _ _).mp (test.overlap c d (Subtype.ext e))
    have same := (test.evaluation c).trans ((congrArg Subtype.val eq).trans (test.evaluation d).symm)
    rw [← Category.assoc,← Category.assoc]
    exact same
  obtain ⟨g, ⟨hg,hp⟩, uniq⟩ := hilbert_glue_over U p q (H.maps U p families)
    compat (H.maps_base U p families)
  exact ⟨g, ⟨hg, hp,
    hilbert_chart_cones_bijective U p q H u families α field rep valid orbit D ok ambient chartsData g hg hp,
    hilbert_chart_cones_geometric_bijective U p q H u families α field rep valid orbit D ok ambient chartsData g hg hp⟩,
    fun h hh => uniq h ⟨hh.1, hh.2.1⟩⟩

end Q473Plus.Effect.Payload

