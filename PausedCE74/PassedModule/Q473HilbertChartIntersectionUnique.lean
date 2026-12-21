import Q473HilbertEmbeddedPivot
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open HilbertParameterCode
theorem embeddedChartIntersectionUnique473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (g : X ⟶ Y) (restrict : ∀ j, U.f j ≫ g = H.maps U p families j)
    (base : g ≫ q = p) (zero : Y ⟶ E) (hz : zero ≫ u = 𝟙 Y) :
    ∃ c : HilbertChartCones (L := L) H u U p families r valid orbit D,
      c.g = g ∧ ∀ (x : markedPoints p L) (j k : Fin D.1),
        c.v x j ≠ 0 → c.v x k ≠ 0 →
        ∃! t : Spec (.of L) ⟶ pullback (c.chart j) (c.chart k),
          t ≫ pullback.fst (c.chart j) (c.chart k) = pivotPoint K j (c.v x) ∧
          t ≫ pullback.snd (c.chart j) (c.chart k) =
            pivotPoint K k (HilbertParameterCode.PivotCompat473.pivotTransition k
              (HilbertParameterCode.PivotCompat473.pivotTransition j (c.v x))) := by
  let c := embeddedToChart473 H u U p families r valid orbit D w g restrict base zero hz
  refine ⟨c, rfl, ?_⟩
  intro x j k hj hk
  rw [HilbertParameterCode.PivotCompat473.pivotTransition_eval (K := K) j k (c.v x) hj hk]
  have h : pivotPoint K j (c.v x) ≫ c.chart j = pivotPoint K k (c.v x) ≫ c.chart k :=
    (c.geom x j hj).trans (c.geom x k hk).symm
  refine ⟨pullback.lift _ _ h, ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩, ?_⟩
  rintro t ⟨ht, ht'⟩
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    exact ht
  · rw [pullback.lift_snd]
    exact ht'
#print axioms embeddedChartIntersectionUnique473
end Q473Plus.Effect.Payload
