import Mathlib.LinearAlgebra.Basis.Defs

namespace Q473Plus.Lie.Greenberg

open scoped BigOperators

variable {R L ι : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [Fintype ι]

theorem lattice_bilinear_expand (b : Module.Basis ι R L)
    (br : L →ₗ[R] L →ₗ[R] L) (x y : L) :
    br x y = ∑ i, ∑ j, (b.repr x i * b.repr y j) • br (b i) (b j) := by
  classical
  conv_lhs =>
    rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem lattice_integral_coefficients (b : Module.Basis ι R L)
    (br : L →ₗ[R] L →ₗ[R] L) (f : L →ₗ[R] R) :
    ∃ (c : ι → ι → ι → R) (a : ι → R),
      (∀ (x y : L) (k : ι), b.repr (br x y) k =
        ∑ i, ∑ j, b.repr x i * b.repr y j * c i j k) ∧
      (∀ x : L, f x = ∑ i, b.repr x i * a i) := by
  classical
  refine ⟨fun i j k => b.repr (br (b i) (b j)) k, fun i => f (b i), ?_, ?_⟩
  · intro x y k
    rw [lattice_bilinear_expand b br x y]
    change b.coord k _ = ∑ i, ∑ j, b.repr x i * b.repr y j * b.coord k (br (b i) (b j))
    simp only [map_sum, map_smul, smul_eq_mul]
  · intro x
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul]

end Q473Plus.Lie.Greenberg
