import Mathlib

namespace Q473.CE74.RegularTrace

/-- The regular representation is left multiplication. Cyclicity of the
operator trace supplies the right radical test from the left one, even
for noncommutative algebras. -/
theorem leftKernel_iff_det {A ι : Type*} [Ring A] [Algebra ℚ A]
    [FiniteDimensional ℚ A] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ A) :
    (∀ x : A, (∀ y : A, LinearMap.trace ℚ A (Algebra.lmul ℚ A (x * y)) = 0) → x = 0) ↔
    (Matrix.of fun i j => LinearMap.trace ℚ A
      (Algebra.lmul ℚ A (b i * b j))).det ≠ 0 := by
  let T : LinearMap.BilinForm ℚ A :=
    LinearMap.compr₂ (Algebra.lmul ℚ A).toLinearMap
      ((LinearMap.trace ℚ A).comp (Algebra.lmul ℚ A).toLinearMap)
  have mat : (Matrix.of fun i j => LinearMap.trace ℚ A
      (Algebra.lmul ℚ A (b i * b j))) = LinearMap.BilinForm.toMatrix b T := by
    ext i j
    rw [Matrix.of_apply, LinearMap.BilinForm.toMatrix_apply]
    rfl
  have symm (x y : A) : T x y = T y x := by
    change LinearMap.trace ℚ A (Algebra.lmul ℚ A (x * y)) =
      LinearMap.trace ℚ A (Algebra.lmul ℚ A (y * x))
    rw [map_mul (Algebra.lmul ℚ A) x y, map_mul (Algebra.lmul ℚ A) y x,
      LinearMap.trace_mul_comm]
  rw [mat, ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b]
  constructor
  · intro h
    refine ⟨h, fun x hx => h x fun y => ?_⟩
    exact (symm x y).trans (hx y)
  · intro h
    exact h.1

end Q473.CE74.RegularTrace
