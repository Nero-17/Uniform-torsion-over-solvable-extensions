import Q473Plus.Effect.MetricTables
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety CornerTransport
open Q473.Polar Coleman Module
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    {R Y W : Type} [NormedRing R] [NormedSpace ℚ R] [FiniteDimensional ℚ R]
    [StarRing R] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Finite Y]
theorem rosati_metric_tables (comparison : IntegralComparison) (hm : 0 < A.dim)
    (L : Subring R) (e : ↥(groundOrder A) ≃+* ↥L)
    (hs : ∀ z ∈ L, star z ∈ L)
    (count : ℕ → ℕ → ℕ) {d : ℕ} (hcard : Nat.card Y ≤ count A.dim d)
    (T : R →+ ℝ) (inv : ∀ x, T (star x) = T x) (sq : ∀ x, ‖x‖^2 = T (star x * x))
    (tr : L →+ ℤ) (restriction : ∀ x : L, T x.val = (tr x : ℝ))
    (degree : T 1 = 2*(A.dim : ℝ))
    (embed : (Fin 4 → R) →+ W) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (point : L → PolarPrime (Coleman.primeCutoff (count A.dim d)) → Y)
    (polar : ∀ z : L, ∀ s t : PolarPrime (Coleman.primeCutoff (count A.dim d)), point z s = point z t →
      ∃ f : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
        (∀ x, f x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (skew z.val)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (skew z.val)) x)) :
    ∃ k ≤ 4*A.dim^2, ∃ D : Coordinates (1 : groundOrder A) k,
      regularCoefficients D ∈ metricTables count A.dim d k := by
  obtain ⟨free,finite,bound⟩ := ground_free_rank comparison A
  let u : ↥(groundOrder A) ≃ₗ[ℤ] L.toAddSubgroup := e.toAddEquiv.toIntLinearEquiv
  let : Module.Finite ℤ L.toAddSubgroup := Module.Finite.of_surjective u.toLinearMap u.surjective
  let : Module.Free ℤ L.toAddSubgroup := Module.Free.of_equiv u
  have unit : ‖(1:R)‖ = Real.sqrt (2*A.dim) := by
    have h := sq 1
    rw [star_one,one_mul,degree] at h
    rw [← h,Real.sqrt_sq (norm_nonneg _)]
  have nz : (1:R) ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at unit
    exact (by positivity : 0 < Real.sqrt (2*(A.dim : ℝ))).ne unit
  have : Nontrivial L.toAddSubgroup := ⟨⟨⟨1,L.one_mem⟩,0,fun h => nz (congrArg Subtype.val h)⟩⟩
  have cap : finrank ℤ L.toAddSubgroup ≤ 4*A.dim^2 := by
    rw [← u.finrank_eq,show 4*A.dim^2 = (2*A.dim)^2 by ring]
    exact bound
  obtain ⟨integer,pos,cs,_⟩ := rosati_data L hs T inv sq tr restriction
  apply transport_metric_table comparison A L e count
  exact integral_table_cover L hs hm hcard Module.finrank_pos cap unit integer embed norm discrete
    point polar (rosatiForm L hs tr) pos cs
end Q473Plus.Effect.RankTables
