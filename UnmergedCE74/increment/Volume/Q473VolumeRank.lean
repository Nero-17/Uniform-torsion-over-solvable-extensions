import CE74TowerVolume53

namespace CEVolume

theorem marked_generic_hilbert_coeff {K : Type*} [Field K] {C : Type*}
    (marked : Finset C) (e deg : C → ℕ)
    (V : ↥marked → Type*) [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)]
    [∀ c, FiniteDimensional K (V c)]
    (hdeg : ∀ c, Module.finrank K (V c) = deg c.val)
    {F : Type*} [AddCommGroup F] [Module K F]
    (split : F ≃ₗ[K] (∀ c : ↥marked, Fin (e c.val) → V c))
    (r : ℕ) (p base err : Polynomial ℝ) (weight : ℝ)
    (comparison : p = (Module.finrank K F) • base + err)
    (lower : err.coeff r = 0)
    (degree : ((r+1).factorial : ℝ) * base.coeff r = weight) :
    ((r+1).factorial : ℝ) * p.coeff r =
      weight * ((∑ c ∈ marked, e c * deg c : ℕ) : ℝ) := by
  classical
  have rank : Module.finrank K F = ∑ c ∈ marked, e c * deg c := by
    rw [split.finrank_eq, finrank_blocks V (fun c => e c.val) (fun c => deg c.val) hdeg]
    exact Finset.sum_attach marked (fun c => e c * deg c)
  rw [comparison, Polynomial.coeff_add, lower, add_zero, Polynomial.coeff_smul,
    nsmul_eq_mul, rank, ← degree]
  ring

end CEVolume
