import Mathlib

namespace Q473.SwapAction1755
open Matrix
open scoped Kronecker

variable {I M K : Type*} [DecidableEq I] [DecidableEq M] [Field K]

def swap : ((I × M) × (I × M)) ≃ ((I × M) × (I × M)) where
  toFun x := ((x.2.1, x.1.2), (x.1.1, x.2.2))
  invFun x := ((x.2.1, x.1.2), (x.1.1, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def repeated (M K : Type*) [DecidableEq M] [Field K] (i j : I) :
    Matrix (I × M) (I × M) K :=
  Matrix.single i j (1 : K) ⊗ₖ (1 : Matrix M M K)

variable [Fintype I]

theorem swap_sum :
    (∑ i : I, ∑ j : I, repeated M K i j ⊗ₖ repeated M K j i) =
    Matrix.of (fun x y : (I × M) × (I × M) => if swap x = y then (1 : K) else 0) := by
  ext ⟨⟨a,u⟩,⟨b,v⟩⟩ ⟨⟨c,w⟩,⟨d,z⟩⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, repeated, Matrix.of_apply]
  rw [Fintype.sum_eq_single a]
  · rw [Fintype.sum_eq_single b]
    · by_cases h₁ : b = c <;> by_cases h₂ : u = w <;>
        by_cases h₃ : a = d <;> by_cases h₄ : v = z <;>
        simp [swap, Matrix.single_apply, Matrix.one_apply, h₁, h₂, h₃, h₄]
    · intro j hj
      simp [Matrix.single_apply, hj]
  · intro i hi
    simp [Matrix.single_apply, hi]

theorem normalized [Fintype M] [Nonempty M] [CharZero K]
    (x y : (I × M) × (I × M)) :
    ((Fintype.card M : K)⁻¹ •
      (∑ i : I, ∑ j : I, repeated M K i j ⊗ₖ repeated M K j i)) x y =
      if swap x = y then (Fintype.card M : K)⁻¹ else 0 := by
  rw [swap_sum, Matrix.smul_apply, Matrix.of_apply]
  split <;> simp

end Q473.SwapAction1755
