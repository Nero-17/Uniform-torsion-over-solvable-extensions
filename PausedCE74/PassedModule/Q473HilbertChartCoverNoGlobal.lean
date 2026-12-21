import Q473HilbertEmbeddedPivot
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open HilbertParameterCode
theorem embeddedChartCoverNoGlobal473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    : (⋃ i : Fin D.1, {x : markedPoints p L |
        ∃ z : Fin D.1 → L, pivotPoint K i z ≫ w.chart i = x.val ≫ w.emb}) = Set.univ ∧
      (∀ (x : markedPoints p L) (i : Fin D.1),
        (∃ z : Fin D.1 → L, pivotPoint K i z ≫ w.chart i = x.val ≫ w.emb) ↔ w.v x i ≠ 0) ∧
      ∀ (x : markedPoints p L) (i j : Fin D.1), w.v x i ≠ 0 → w.v x j ≠ 0 →
        ∃! t : Spec (.of L) ⟶ pullback (w.chart i) (w.chart j),
          t ≫ pullback.fst (w.chart i) (w.chart j) = pivotPoint K i (w.v x) ∧
          t ≫ pullback.snd (w.chart i) (w.chart j) = pivotPoint K j (w.v x) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := w.nz x
    exact Set.mem_iUnion.mpr ⟨i, w.v x, w.geom x i hi⟩
  · intro x i
    constructor
    · rintro ⟨z, hz⟩
      exact w.support x i z hz
    · intro hi
      exact ⟨w.v x, w.geom x i hi⟩
  · intro x i j hi hj
    have h : pivotPoint K i (w.v x) ≫ w.chart i = pivotPoint K j (w.v x) ≫ w.chart j :=
      (w.geom x i hi).trans (w.geom x j hj).symm
    refine ⟨pullback.lift _ _ h, ⟨by simp, by simp⟩, ?_⟩
    rintro t ⟨ht, ht'⟩
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact ht
    · rw [pullback.lift_snd]
      exact ht'
#print axioms embeddedChartCoverNoGlobal473
end Q473Plus.Effect.Payload
