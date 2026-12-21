import Q473HilbertJointFamily
import HilbertPolarGeometry
import HilbertGeometryCode
import Q473HilbertGlobalFibre
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_polar_atlas_family473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (geometry : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertPolarGeometry (L := L) H u U p families ambient valid orbit D))
    :
    ∃ A : H.Family p, Function.Bijective (H.classify p A).val ∧
      (∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ (H.classify p A).val)) ∧
      (∀ i, H.pullClass473 A (U.f i) rfl = families i) ∧
      ∀ (L : Type) [Field L] [Algebra K L]
        (w : HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D)
        (a : hilbertChartPoints U p L),
        ∃ b, Joint.relation D.2.2.2 (id : K → K)
          (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre A (chartImage U p a))))
            w.code (w.framed _) b)
          ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a) := by
  have embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D) := by
    intro L inst closed alg
    obtain ⟨w⟩ := geometry L
    obtain ⟨marked⟩ := HilbertPolarGeometry.marked H u U p families ambient valid orbit D w
    exact HilbertMarkedGeometry.embedded H u U p families ambient valid orbit D marked
  obtain ⟨g, ⟨_, _, bij, geo, A, hA, res, graph⟩, _⟩ :=
    hilbert_joint_family473 U p q H u families α field rep valid orbit D ok ambient embedded
  refine ⟨A, ?_, ?_, res, ?_⟩
  · rw [hA]
    exact bij
  · intro F inst closed
    rw [hA]
    exact geo F
  · intro L inst alg w a
    exact (graph L w a).2
end Q473Plus.Effect.Payload
