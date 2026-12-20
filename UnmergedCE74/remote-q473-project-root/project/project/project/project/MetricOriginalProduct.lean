import MetricWeilLevel
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Q473.Variety
variable {K : Type} [Field K] [NumberField K]

private theorem metric_square_surj {A : AbelianVariety K} (B : BinaryProduct A A)
    (n : ℕ) (h : ∀ t : A.Points, ∃ x : A.Points, n • x = t) :
    ∀ t : B.variety.Points, ∃ x : B.variety.Points, n • x = t := by
  intro t
  obtain ⟨x,hx⟩ := h (B.points t).1
  obtain ⟨y,hy⟩ := h (B.points t).2
  refine ⟨B.points.symm (x,y), B.points.injective ?_⟩
  rw [map_nsmul, B.points.apply_symm_apply]
  exact Prod.ext hx hy

theorem metric_original_product (geom : ProductGeometry) (A : AbelianVariety K)
    (u : ℕ) (h : ∀ t : A.Points, ∃ x : A.Points, (3:ℕ)^u • x = t) :
    ∃ (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety),
      B.variety.dim = 2 * A.dim ∧ P.variety.dim = 4 * A.dim ∧
      (∀ t : P.variety.Points, ∃ x : P.variety.Points, (3:ℕ)^u • x = t) ∧
      ∀ x : ↥(division P.variety.Points (3^u)),
        let z := divisionPair P.points (3^u) x
        (z.1.val, z.2.val) = P.points x.val := by
  obtain ⟨B⟩ := geom.prod A A
  obtain ⟨P⟩ := geom.prod B.variety B.variety
  refine ⟨B,P,by rw [B.dim, two_mul],by rw [P.dim, B.dim]; omega,
    metric_square_surj P _ (metric_square_surj B _ h), ?_⟩
  intro x
  rfl
#print axioms metric_original_product
end Q473Plus.Effect.RankTables
