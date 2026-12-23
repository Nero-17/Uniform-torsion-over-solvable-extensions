import Mathlib

namespace Q473.S06_17200

variable {K : Type*} [Field K] {m s : ℕ}

abbrev Block (K : Type*) (m s : ℕ) :=
  Matrix (Fin m) (Fin m) (Matrix (Fin s) (Fin s) K)

abbrev Flat (K : Type*) (m s : ℕ) :=
  Matrix (Fin m × Fin s) (Fin m × Fin s) K

def flatten : Block K m s ≃+* Flat K m s where
  toFun A := Matrix.of fun i j => A i.1 j.1 i.2 j.2
  invFun B := Matrix.of fun i j => Matrix.of fun a b => B (i,a) (j,b)
  left_inv A := by ext i j a b; rfl
  right_inv B := by ext i j; rfl
  map_add' A B := by ext i j; rfl
  map_mul' A B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply,
      Fintype.sum_prod_type]

open scoped TensorProduct

theorem split_blocks {F D : Type*} [Field F] [Algebra ℚ F]
    [DivisionRing D] [Algebra ℚ D] [Algebra F D]
    [CharZero K] [Algebra ℚ K] [IsAlgClosed K]
    (B : (F →ₐ[ℚ] K) → Type*) [∀ σ, Ring (B σ)]
    (center : (K ⊗[ℚ] Matrix (Fin m) (Fin m) D) ≃+* (∀ σ, B σ))
    (split : ∀ σ, B σ ≃+* Block K m s) :
    Nonempty ((K ⊗[ℚ] Matrix (Fin m) (Fin m) D) ≃+*
      ((F →ₐ[ℚ] K) → Flat K m s)) ∧
      Fintype.card (Fin m × Fin s) = m * s := by
  let e := fun σ => (split σ).trans flatten
  refine ⟨⟨center.trans ?_⟩, by simp⟩
  exact {
    toFun := fun x σ => e σ (x σ)
    invFun := fun y σ => (e σ).symm (y σ)
    left_inv := fun x => funext fun σ => (e σ).symm_apply_apply (x σ)
    right_inv := fun y => funext fun σ => (e σ).apply_symm_apply (y σ)
    map_add' := fun x y => funext fun σ => map_add (e σ) (x σ) (y σ)
    map_mul' := fun x y => funext fun σ => map_mul (e σ) (x σ) (y σ)
  }

end Q473.S06_17200
