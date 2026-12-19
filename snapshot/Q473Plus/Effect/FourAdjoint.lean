import Q473Plus.Effect.FineHomology
import Mathlib.LinearAlgebra.Determinant
namespace Q473Plus.Effect.RankTables
open Matrix Module
variable {V R : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [Ring R] [StarRing R] [Module R V]
noncomputable def fourPair (b : V →ₗ[ℚ] Dual ℚ V) :
    (Fin 4 → V) →ₗ[ℚ] Dual ℚ (Fin 4 → V) where
  toFun x :=
    { toFun := fun y => ∑ i, b (x i) (y i)
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum]

theorem four_det_adjoint (b : V →ₗ[ℚ] Dual ℚ V) (nd : Function.Injective b)
    (adj : ∀ (a : R) x y, b (a • x) y = b x (star a • y))
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (act : ∀ M x i, rep M x i = ∑ j, M i j • x j)
    (M : Matrix (Fin 4) (Fin 4) R) : (rep Mᴴ).det = (rep M).det := by
  have inj : Function.Injective (fourPair b) := by
    intro x y h
    funext i
    apply nd
    ext z
    have hv := DFunLike.congr_fun h (Pi.single i z)
    change ∑ j, b (x j) ((Pi.single i z : Fin 4 → V) j) =
      ∑ j, b (y j) ((Pi.single i z : Fin 4 → V) j) at hv
    simpa [Pi.single_apply, apply_ite] using hv
  let e := LinearEquiv.ofInjectiveOfFinrankEq (fourPair b) inj (by rw [Subspace.dual_finrank_eq])
  have he : ∀ x y, e (rep Mᴴ x) y = e x (rep M y) := by
    intro x y
    change ∑ i, b (rep Mᴴ x i) (y i) = ∑ j, b (x j) (rep M y j)
    simp only [act, map_sum, LinearMap.sum_apply, conjTranspose_apply, adj, star_star]
    rw [Finset.sum_comm]
  have eq : e.toLinearMap ∘ₗ rep Mᴴ ∘ₗ e.symm.toLinearMap = (rep M).dualMap := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change e (rep Mᴴ (e.symm x)) y = x (rep M y)
    rw [he, e.apply_symm_apply]
  rw [← LinearMap.det_conj (rep Mᴴ) e, eq, LinearMap.det_dualMap]
end Q473Plus.Effect.RankTables
