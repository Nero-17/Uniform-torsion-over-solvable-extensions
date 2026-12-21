import Q473HilbertEmbeddedPivot
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open HilbertParameterCode
theorem embeddedCommonPivotUnique473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (x : markedPoints p L) (i j k : Fin D.1) (a b c : Fin D.1 → L)
    (ha : pivotPoint K i a ≫ w.chart i = x.val ≫ w.emb)
    (hb : pivotPoint K j b ≫ w.chart j = x.val ≫ w.emb)
    (hc : pivotPoint K k c ≫ w.chart k = x.val ≫ w.emb) :
    pivotPoint K k c = pivotPoint K k (w.v x) ∧
    pivotPoint K k (HilbertParameterCode.PivotCompat473.pivotTransition k (HilbertParameterCode.PivotCompat473.pivotTransition i (w.v x))) = pivotPoint K k c ∧
    pivotPoint K k (HilbertParameterCode.PivotCompat473.pivotTransition k (HilbertParameterCode.PivotCompat473.pivotTransition j (w.v x))) = pivotPoint K k c := by
  letI : Mono (w.chart k) := w.chartsMono k
  have hk := w.support x k c hc
  have he : pivotPoint K k c = pivotPoint K k (w.v x) := by
    apply (cancel_mono (w.chart k)).mp
    exact hc.trans (w.geom x k hk).symm
  rw [HilbertParameterCode.PivotCompat473.pivotTransition_eval (K := K) i k (w.v x) (w.support x i a ha) hk,
      HilbertParameterCode.PivotCompat473.pivotTransition_eval (K := K) j k (w.v x) (w.support x j b hb) hk]
  exact ⟨he, he.symm, he.symm⟩
#print axioms embeddedCommonPivotUnique473
end Q473Plus.Effect.Payload

