import Q473HilbertConesOnly
import Q473HilbertConesBijective
import Q473HilbertConesGeometric
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem d06_local_comparison {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
    ∀ (F : Type) [Field F] [IsAlgClosed F] (i j : U.I₀)
      (x : Spec (.of F) ⟶ U.X i) (y : Spec (.of F) ⟶ U.X j),
      x ≫ U.f i = y ≫ U.f j ↔
      x ≫ H.maps U p families i = y ≫ H.maps U p families j := by
  obtain ⟨g, ⟨hg, _, _, geo⟩, _⟩ :=
    hilbert_cones_only_glued473 U p q H u families α field rep valid orbit D ok ambient chartsData
  intro F _ _ i j x y
  rw [← hg i, ← hg j, ← Category.assoc, ← Category.assoc]
  exact ⟨fun h => congrArg (fun z : Spec (.of F) ⟶ X => z ≫ g) h, (geo F).1⟩

end Q473Plus.Effect.Payload

