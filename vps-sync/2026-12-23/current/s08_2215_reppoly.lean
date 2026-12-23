import Mathlib

namespace Q473.CE74.RepPoly
open MvPolynomial

abbrev Vars (r m : ℕ) :=
  (Fin r × Fin r × Fin r) ⊕ ((Fin r × Fin m × Fin m) ⊕ Fin m)

variable {r m : ℕ}

noncomputable def relation (i j : Fin r) (a b : Fin m) : MvPolynomial (Vars r m) ℤ :=
  ((∑ t : Fin m, X (.inr (.inl (i,a,t))) * X (.inr (.inl (j,t,b)))) -
   (∑ t : Fin m, X (.inr (.inl (j,a,t))) * X (.inr (.inl (i,t,b))))) -
   ∑ k : Fin r, X (.inl (i,j,k)) * X (.inr (.inl (k,a,b)))

variable {R : Type*} [CommRing R] (v : Vars r m → R)

def mat (i : Fin r) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun a b => v (.inr (.inl (i,a,b)))

theorem eval_relation (i j : Fin r) (a b : Fin m) :
    aeval v (relation i j a b) =
      (mat v i * mat v j - mat v j * mat v i) a b -
      (∑ k : Fin r, v (.inl (i,j,k)) • mat v k) a b := by
  simp only [relation, map_sub, map_sum, map_mul, aeval_X, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mat, Matrix.of_apply]

theorem vanish_iff :
    (∀ (i j : Fin r) (a b : Fin m), aeval v (relation i j a b) = 0) ↔
    ∀ i j : Fin r, mat v i * mat v j - mat v j * mat v i =
      ∑ k : Fin r, v (.inl (i,j,k)) • mat v k := by
  constructor
  · intro h i j
    ext a b
    exact sub_eq_zero.mp ((eval_relation v i j a b).symm.trans (h i j a b))
  · intro h i j a b
    rw [eval_relation, h i j, sub_self]

end Q473.CE74.RepPoly
