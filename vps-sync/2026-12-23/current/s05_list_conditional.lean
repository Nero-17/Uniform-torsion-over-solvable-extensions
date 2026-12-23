import Mathlib

namespace Q473.CE74.List1506
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def passes (c : ι → ι → ι → ℚ) (D : Matrix ι ι ℚ) : Prop :=
  (∀ i j k, ∃ a : ℤ, c i j k = a) ∧
  (∀ i j k r, ∑ t, c i j t * c t k r = ∑ t, c j k t * c i t r) ∧
  (∃ u : ι → ℤ, ∀ j r,
    (∑ t, (u t : ℚ) * c t j r) = (if j = r then 1 else 0) ∧
    (∑ t, (u t : ℚ) * c j t r) = (if j = r then 1 else 0)) ∧
  D.det ≠ 0

variable {E : Type*} [Ring E] (b : Module.Basis ι ℤ E)

private theorem leftCoord (x y : E) (r : ι) :
    (∑ t, b.repr x t * b.repr (b t * y) r) = b.repr (x * y) r := by
  have h : ∑ t, b.repr x t • (b t * y) = x * y := by
    simp_rw [← smul_mul_assoc]
    rw [← Finset.sum_mul, b.sum_repr]
  have hcoord := congrArg (b.coord r) h
  simp only [map_sum, map_smul, smul_eq_mul] at hcoord
  exact hcoord

private theorem rightCoord (x y : E) (r : ι) :
    (∑ t, b.repr y t * b.repr (x * b t) r) = b.repr (x * y) r := by
  have h : ∑ t, b.repr y t • (x * b t) = x * y := by
    simp_rw [← mul_smul_comm]
    rw [← Finset.mul_sum, b.sum_repr]
  have hcoord := congrArg (b.coord r) h
  simp only [map_sum, map_smul, smul_eq_mul] at hcoord
  exact hcoord

theorem actual_passes (c : ι → ι → ι → ℚ) (D : Matrix ι ι ℚ)
    (hc : ∀ i j k, c i j k = (b.repr (b i * b j) k : ℚ))
    (traceCriterion : D.det ≠ 0) : passes c D := by
  refine ⟨fun i j k => ⟨_, hc i j k⟩, ?_, ⟨fun t => b.repr 1 t, ?_⟩, traceCriterion⟩
  · intro i j k r
    simp only [hc, ← Int.cast_mul, ← Int.cast_sum, leftCoord, rightCoord, mul_assoc]
  · intro j r
    simp only [hc, ← Int.cast_mul, ← Int.cast_sum, leftCoord, rightCoord, one_mul, mul_one]
    simp [Module.Basis.repr_self, Finsupp.single_apply]

end Q473.CE74.List1506
