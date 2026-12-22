import Q473Plus.Effect.OrbitQuery

namespace Q473Plus.Effect.Atlas
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

def matrixAll (one : R) : {n : ℕ} → (Fin n → Test R I) → Test R I
  | 0, _ => .zero (.sub (.coeff one) (.coeff one))
  | _n+1, t => .conj (t 0) (matrixAll one (t ∘ Fin.succ))

theorem matrixAll_spec (c : R → k) (one : R) (t : Fin r → Test R I) (x : I → Ω) :
    (matrixAll one t).holds c x ↔ ∀ i, (t i).holds c x := by
  induction r with
  | zero => simp [matrixAll, Test.holds, Formula.poly]
  | succ n ih => rw [matrixAll, Test.holds, ih, Fin.forall_fin_succ]; rfl

def matrixSum (one : R) : {n : ℕ} → (Fin n → Formula R I) → Formula R I
  | 0, _ => .sub (.coeff one) (.coeff one)
  | _n+1, t => .add (t 0) (matrixSum one (t ∘ Fin.succ))

theorem matrixSum_spec (c : R → k) (one : R) (t : Fin r → Formula R I) (x : I → Ω) :
    aeval x ((matrixSum one t).poly c) = ∑ i, aeval x ((t i).poly c) := by
  induction r with
  | zero => simp [matrixSum, Formula.poly]
  | succ n ih => rw [matrixSum, Formula.poly, map_add, ih, Fin.sum_univ_succ]; rfl

def matrixTest (one : R) (a b : Fin r → Fin r → I) : Test R I :=
  matrixAll one fun i => matrixAll one fun j =>
    .zero (.sub (matrixSum one fun l => .mul (.var (a i l)) (.var (b l j)))
      (if i = j then .coeff one else .sub (.coeff one) (.coeff one)))

theorem matrixTest_spec (c : R → k) (one : R) (hone : c one = 1)
    (a b : Fin r → Fin r → I) (x : I → Ω) :
    (matrixTest one a b).holds c x ↔
      (Matrix.of fun i j => x (a i j)) * (Matrix.of fun i j => x (b i j)) = 1 := by
  rw [matrixTest, matrixAll_spec, ← Matrix.ext_iff]
  apply forall_congr'
  intro i
  rw [matrixAll_spec]
  apply forall_congr'
  intro j
  rw [Test.holds, Formula.poly, map_sub, sub_eq_zero, matrixSum_spec, Matrix.mul_apply,
    Matrix.one_apply]
  by_cases h : i = j <;> simp [h, Formula.poly, hone]

end Q473Plus.Effect.Atlas
