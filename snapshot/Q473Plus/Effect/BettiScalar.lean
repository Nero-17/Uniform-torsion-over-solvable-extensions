import Q473Plus.Effect.PeriodBetti
import Mathlib.LinearAlgebra.Charpoly.BaseChange
namespace Q473Plus.Effect.RankTables
open scoped TensorProduct
open Module
variable {S V : Type} [AddCommGroup S] [Module ℝ S]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem betti_det (comparison : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] S)
    (f : Module.End ℚ V) (g : Module.End ℝ S)
    (h : ∀ x, g (comparison (1 ⊗ₜ[ℚ] x)) = comparison (1 ⊗ₜ[ℚ] f x)) :
    g.det = (f.det : ℝ) := by
  have he : ∀ v, g (comparison v) = comparison (f.baseChange ℝ v) := by
    intro v
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul r x =>
      have eq : r ⊗ₜ[ℚ] x = r • ((1:ℝ) ⊗ₜ[ℚ] x) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [eq,map_smul,map_smul,h,map_smul,map_smul]
      rfl
  have conj : g = comparison.toLinearMap ∘ₗ f.baseChange ℝ ∘ₗ comparison.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := comparison.surjective x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,he]
  rw [conj,LinearMap.det_conj,LinearMap.det_baseChange]
  simp

theorem betti_faithful {E : Type} [Ring E] [StarRing E] (op : E →+* Module.End ℝ S)
    (tr : E →+ ℤ) (pos : ∀ y : E, y ≠ 0 → 0 < tr (star y * y))
    (agree : ∀ y, LinearMap.trace ℝ S (op y) = (tr y : ℝ)) : Function.Injective op := by
  intro x y eq
  by_contra h
  have ht := agree (star (x-y) * (x-y))
  rw [map_mul,map_sub,eq,sub_self,mul_zero,map_zero] at ht
  have hp : (0:ℝ) < (tr (star (x-y) * (x-y)) : ℝ) := by exact_mod_cast pos _ (sub_ne_zero.mpr h)
  exact hp.ne ht
end Q473Plus.Effect.RankTables
