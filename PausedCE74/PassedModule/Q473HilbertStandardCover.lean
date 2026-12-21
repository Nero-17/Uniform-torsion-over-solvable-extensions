import Q473HilbertEmbeddedPivot
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open HilbertParameterCode
theorem embeddedStandardCover473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (V : w.P.OpenCover.{0}) :
    (⋃ i : V.I₀, w.emb ⁻¹' Set.range (V.f i)) = Set.univ ∧
    ∀ i j : V.I₀, IsOpen (w.emb ⁻¹' Set.range (V.f i)) ∧
      IsOpen ((w.emb ⁻¹' Set.range (V.f i)) ∩ (w.emb ⁻¹' Set.range (V.f j))) := by
  constructor
  · apply Set.eq_univ_of_forall
    intro x
    let i := V.idx (w.emb x)
    exact Set.mem_iUnion.mpr ⟨i, V.covers (w.emb x)⟩
  · intro i j
    have hi := (V.f i).isOpenEmbedding.isOpen_range.preimage w.emb.continuous
    have hj := (V.f j).isOpenEmbedding.isOpen_range.preimage w.emb.continuous
    exact ⟨hi, hi.inter hj⟩
#print axioms embeddedStandardCover473
theorem embeddedStandardChartRanges473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (V : w.P.OpenCover.{0}) (idx : Fin D.1 → V.I₀)
    (ranges : ∀ i, Set.range (w.chart i) = Set.range (V.f (idx i)))
    (i j : Fin D.1) :
    IsOpen (w.emb ⁻¹' Set.range (w.chart i)) ∧
    IsOpen ((w.emb ⁻¹' Set.range (w.chart i)) ∩ (w.emb ⁻¹' Set.range (w.chart j))) := by
  rw [ranges i, ranges j]
  exact (embeddedStandardCover473 H u U p families r valid orbit D w V).2 (idx i) (idx j)
#print axioms embeddedStandardChartRanges473
end Q473Plus.Effect.Payload
