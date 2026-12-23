import Mathlib

namespace Q473.CE74
namespace Columns17201

variable {K : Type*} [Field K] {m s t : ℕ}

def columns :
    (Fin t → Fin m → Matrix (Fin s) (Fin s) K) ≃ₗ[K]
    (Fin t × Fin s → Fin m × Fin s → K) where
  toFun x c r := x c.1 r.1 r.2 c.2
  invFun y a i := Matrix.of fun b j => y (a, j) (i, b)
  left_inv x := by funext a i; ext b j; rfl
  right_inv y := by funext c r; rfl
  map_add' _ _ := by funext c r; rfl
  map_smul' _ _ := by funext c r; rfl

def flatten (A : Matrix (Fin m) (Fin m) (Matrix (Fin s) (Fin s) K)) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) K :=
  Matrix.of fun r q => A r.1 q.1 r.2 q.2

theorem standard_columns
    (A : Matrix (Fin m) (Fin m) (Matrix (Fin s) (Fin s) K))
    (x : Fin t → Fin m → Matrix (Fin s) (Fin s) K) :
    Fintype.card (Fin t × Fin s) = t * s ∧
    Fintype.card (Fin m × Fin s) = m * s ∧
    ∀ c : Fin t × Fin s,
      columns (fun a => A.mulVec (x a)) c =
        (flatten A).mulVec (columns x c) := by
  refine ⟨by simp, by simp, ?_⟩
  intro c
  funext r
  change (A.mulVec (x c.1) r.1) r.2 c.2 = _
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  rfl

end Columns17201
end Q473.CE74
