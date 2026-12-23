import Mathlib

namespace Q473.Corner

variable {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]

-- In a lattice basis, i includes the first A and p extracts it.
def compress (e : Matrix X X ℤ) : Matrix X X ℤ →ₗ[ℤ] Matrix X X ℤ where
  toFun x := e * x * e
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' r x := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

theorem corner (i : Matrix X A ℤ) (p : Matrix A X ℤ) (split : p * i = 1)
    (x y : Matrix X X ℤ) :
    let e := i * p
    let C := compress e
    e * e = e ∧ C (C x) = C x ∧
    Matrix.trace (C x * y) = Matrix.trace (x * C y) ∧
    C x * (1 - e) = 0 ∧
    C x = i * (p * x * i) * p ∧
    Matrix.trace (C x) = Matrix.trace (p * x * i) := by
  let e := i * p
  have he : e * e = e := by
    change i * p * (i * p) = i * p
    rw [← Matrix.mul_assoc, Matrix.mul_assoc i p i, split, Matrix.mul_one]
  change e * e = e ∧ e * (e * x * e) * e = e * x * e ∧
    Matrix.trace (e * x * e * y) = Matrix.trace (x * (e * y * e)) ∧
    e * x * e * (1 - e) = 0 ∧ e * x * e = i * (p * x * i) * p ∧
    Matrix.trace (e * x * e) = Matrix.trace (p * x * i)
  have h : e * x * e = i * (p * x * i) * p := by
    simp only [e, Matrix.mul_assoc]
  refine ⟨he, ?_, ?_, ?_, h, ?_⟩
  · rw [← mul_assoc e (e * x) e, ← mul_assoc e e x, he, mul_assoc (e * x) e e, he]
  · rw [mul_assoc (e * x) e y, mul_assoc e x (e * y),
        Matrix.trace_mul_comm e (x * (e * y)), mul_assoc]
  · rw [mul_sub, mul_one, mul_assoc (e * x) e e, he, sub_self]
  · rw [h, Matrix.trace_mul_comm (i * (p * x * i)) p,
        ← Matrix.mul_assoc, split, Matrix.one_mul]

end Q473.Corner
