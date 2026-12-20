import HilbertReal24Top
import HilbertSmoothClassified
import ClassBijective
import HilbertGlue
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_chart_cones_geometric_bijective {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (chartsData : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartCones (L := L) H u U p families ambient valid orbit D))
    (g : X ⟶ Y) (hg : ∀ i, U.f i ≫ g = H.maps U p families i)
    (hp : g ≫ q = p) :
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
      Nonempty (LocalMarkedTest U p q (H.maps U p families) L) := by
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
    exact ⟨o.toLocal⟩
  have lifts : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (y : Spec (.of L) ⟶ Y), y ≫ q = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
      ∃! x : Spec (.of L) ⟶ X, x ≫ g = y := by
    intro L _ _ _ y hy
    obtain ⟨T⟩ := tests L
    obtain ⟨a, ha⟩ := T.framed ⟨y,hy⟩
    have ea : (T.classify a).val = y := congrArg Subtype.val ha
    obtain ⟨x, ⟨c,hc,ec⟩, hx⟩ := T.test a
    refine ⟨x.val, ?_, ?_⟩
    · change x.val ≫ g = y
      rw [← hc, Category.assoc, hg, T.localClass, (T.comparison _ _).mp ec, ea]
    · intro z hz
      have hzbase : z ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
        rw [← hp, ← Category.assoc, hz, hy]
      obtain ⟨d,hd⟩ := T.cover ⟨z,hzbase⟩
      change T.lift d ≫ U.f (T.index d) = z at hd
      refine congrArg Subtype.val (hx ⟨z,hzbase⟩ ?_)
      refine ⟨d, hd, (T.comparison _ _).mpr (Subtype.ext ?_)⟩
      rw [← T.localClass, ← hg, ← Category.assoc, hd, hz, ea]
  intro F _ _
  have lift (y : Spec (.of F) ⟶ Y) : ∃! x : Spec (.of F) ⟶ X, x ≫ g = y := by
    letI := (Spec.preimage (y ≫ q)).hom.toAlgebra
    exact lifts F y (Spec.map_preimage (y ≫ q)).symm
  constructor
  · intro a b h
    obtain ⟨x, _, uniq⟩ := lift (b ≫ g)
    exact (uniq a h).trans (uniq b rfl).symm
  · intro y
    exact (lift y).exists

#print axioms hilbert_chart_cones_geometric_bijective
end Q473Plus.Effect.Payload



