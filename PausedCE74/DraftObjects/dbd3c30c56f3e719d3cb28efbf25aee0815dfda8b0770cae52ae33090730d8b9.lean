import Q473HilbertEmbeddedPivot
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open HilbertParameterCode
theorem embeddedChartOpenLocus473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (chartOpen : ∀ i, IsOpen (Set.range (w.chart i).base)) (i j : Fin D.1) :
    IsOpen (w.emb.base ⁻¹' Set.range (w.chart i).base) ∧
    IsOpen ((w.emb.base ⁻¹' Set.range (w.chart i).base) ∩
      (w.emb.base ⁻¹' Set.range (w.chart j).base)) := by
  have hi := (chartOpen i).preimage w.emb.base.continuous
  have hj := (chartOpen j).preimage w.emb.base.continuous
  exact ⟨hi, hi.inter hj⟩
#print axioms embeddedChartOpenLocus473
end Q473Plus.Effect.Payload
