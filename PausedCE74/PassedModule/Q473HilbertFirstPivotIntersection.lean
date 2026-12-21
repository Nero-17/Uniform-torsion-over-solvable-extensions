import Q473HilbertChartIntersectionUnique
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open HilbertParameterCode
theorem embeddedFirstPivotIntersection473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (g : X ⟶ Y) (restrict : ∀ j, U.f j ≫ g = H.maps U p families j)
    (base : g ≫ q = p) (zero : Y ⟶ E) (hz : zero ≫ u = 𝟙 Y) :
    ∃ c : HilbertChartCones (L := L) H u U p families r valid orbit D,
      c.g = g ∧ ∀ x : markedPoints p L, ∃ j : Fin D.1,
        c.v x j ≠ 0 ∧ (∀ i, i < j → c.v x i = 0) ∧
        ∀ k : Fin D.1, c.v x k ≠ 0 →
          ∃! t : Spec (.of L) ⟶ pullback (c.chart j) (c.chart k),
            t ≫ pullback.fst (c.chart j) (c.chart k) = pivotPoint K j (c.v x) ∧
            t ≫ pullback.snd (c.chart j) (c.chart k) =
              pivotPoint K k (HilbertParameterCode.PivotCompat473.pivotTransition k
                (HilbertParameterCode.PivotCompat473.pivotTransition j (c.v x))) ∧
            (t ≫ pullback.fst (c.chart j) (c.chart k)) ≫ c.chart j = x.val ≫ c.emb ∧
            (t ≫ pullback.snd (c.chart j) (c.chart k)) ≫ c.chart k = x.val ≫ c.emb := by
  classical
  obtain ⟨c, hg, lift⟩ := embeddedChartIntersectionUnique473 H u U p families r valid orbit D
    w g restrict base zero hz
  refine ⟨c, hg, ?_⟩
  intro x
  let indices := Finset.univ.filter (fun i : Fin D.1 => c.v x i ≠ 0)
  have existsIndex : indices.Nonempty := by
    obtain ⟨i, hi⟩ := c.nz x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := indices.min' existsIndex
  have hj : c.v x j ≠ 0 := (Finset.mem_filter.mp (indices.min'_mem existsIndex)).2
  refine ⟨j, hj, ?_, ?_⟩
  · intro i hi
    by_contra h
    exact (not_le_of_gt hi) (indices.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  intro k hk
  obtain ⟨t, ⟨ht, ht'⟩, unique⟩ := lift x j k hj hk
  refine ⟨t, ⟨ht, ht', ?_, ?_⟩, ?_⟩
  · rw [ht, c.geom x j hj]
  · rw [ht', HilbertParameterCode.PivotCompat473.pivotTransition_eval (K := K) j k (c.v x) hj hk,
      c.geom x k hk]
  · intro s hs
    exact unique s ⟨hs.1, hs.2.1⟩
#print axioms embeddedFirstPivotIntersection473
end Q473Plus.Effect.Payload
