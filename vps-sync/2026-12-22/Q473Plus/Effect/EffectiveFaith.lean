import Q473Plus.Effect.ProductBetti
open scoped TensorProduct
namespace Q473Plus.Effect.RankTables

theorem effective_faith {E S X : Type} [Ring E] [StarRing E] [AddCommGroup S]
    [Module ℝ S] [FiniteDimensional ℝ S] [AddCommGroup X] [Module ℚ X]
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (op : E →+* Module.End ℝ S)
    (agree : ∀ y, LinearMap.trace ℝ S (op y) = (etr y : ℝ))
    (comparison : (ℝ ⊗[ℚ] X) ≃ₗ[ℝ] S) (a b : E)
    (eq : ∀ x, op a (comparison (1 ⊗ₜ[ℚ] x)) = op b (comparison (1 ⊗ₜ[ℚ] x))) :
    a = b := by
  have hop : op a = op b := by
    apply LinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := comparison.surjective z
    induction w using TensorProduct.inductionOn with
    | tmul r x =>
      have h : r ⊗ₜ[ℚ] x = r • ((1 : ℝ) ⊗ₜ[ℚ] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h, map_smul, map_smul, map_smul, eq]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  by_contra h
  have pos : (0 : ℝ) < (etr (star (a-b) * (a-b)) : ℝ) := by
    exact_mod_cast epos (a-b) (sub_ne_zero.mpr h)
  rw [← agree, map_mul, map_sub, hop, sub_self, mul_zero, map_zero] at pos
  exact lt_irrefl _ pos

end Q473Plus.Effect.RankTables
