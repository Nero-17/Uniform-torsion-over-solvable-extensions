import Mathlib

namespace Q473.CE74.LiePoly2215
open MvPolynomial
abbrev Vars (r m : ℕ) :=
  (Fin r × Fin r × Fin r) ⊕ ((Fin r × Fin m × Fin m) ⊕ Fin m)

variable {r m : ℕ}
noncomputable def coeffX (m : ℕ) (i j k : Fin r) : MvPolynomial (Vars r m) ℤ :=
  X (Sum.inl (i,j,k))

noncomputable def diag (m : ℕ) (i k : Fin r) := coeffX m i i k
noncomputable def skew (m : ℕ) (i j k : Fin r) :=
  coeffX m i j k + coeffX m j i k
noncomputable def jac (m : ℕ) (i j k l : Fin r) :=
  ∑ a : Fin r, (coeffX m j k a * coeffX m i a l +
    coeffX m k i a * coeffX m j a l + coeffX m i j a * coeffX m k a l)

variable {R : Type*} [CommRing R]
def structureConst (x : Vars r m → R) (i j k : Fin r) : R :=
  x (Sum.inl (i,j,k))

theorem equations_iff (x : Vars r m → R) :
    ((∀ i k : Fin r, aeval x (diag m i k) = 0) ∧
     (∀ i j k : Fin r, aeval x (skew m i j k) = 0) ∧
     (∀ i j k l : Fin r, aeval x (jac m i j k l) = 0)) ↔
    ((∀ i k : Fin r, structureConst x i i k = 0) ∧
     (∀ i j k : Fin r, structureConst x i j k + structureConst x j i k = 0) ∧
     (∀ i j k l : Fin r, (∑ a : Fin r,
        (structureConst x j k a * structureConst x i a l +
         structureConst x k i a * structureConst x j a l +
         structureConst x i j a * structureConst x k a l)) = 0)) := by
  simp only [diag, skew, jac, coeffX, structureConst, map_sum, map_add, map_mul, aeval_X]

end Q473.CE74.LiePoly2215
