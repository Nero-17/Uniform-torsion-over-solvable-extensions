import Mathlib

/-! Integral Gram matrix in the fourth-power construction of §3.2.
The coefficient ring can be noncommutative. We work with the numerator
p T, so no hypothesis on division by integers in that ring is needed. -/

namespace Q473.Polar

variable {R : Type*} [Ring R] [StarRing R]

/-- The two-by-two skew block built from an endomorphism. -/
def skewBlock (z : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, z; -star z, 0]

theorem skewBlock_star (z : R) : star (skewBlock z) = -skewBlock z := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [skewBlock, Matrix.star_apply]

/-- The scalar factor, with its lower right entry left free for the Gram calculation. -/
def scalarFactor (S : Type*) [Ring S] (a c b : ℤ) : Matrix (Fin 2) (Fin 2) S :=
  !![1, (c : S); (a : S), (b : S)]

theorem scalarFactor_gram (a c b : ℤ) :
    star (scalarFactor R a c b) * scalarFactor R a c b =
      !![((1 + a * a : ℤ) : R), ((c + a * b : ℤ) : R);
         ((c + a * b : ℤ) : R), ((c * c + b * b : ℤ) : R)] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarFactor, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Int.cast_comm b (a : R)]

/-- The lower shear times the diagonal factor after clearing the denominator. -/
def shearNumerator (N : ℤ) (Z : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; Z, (N : R)]

/-- Both diagonal coefficients of the scalar Gram matrix vanish modulo N.
The off-diagonal coefficient cancels against its adjoint in the leading block. -/
theorem shearNumerator_gram (N A B D : ℤ) (Z : R) (hZ : star Z = -Z)
    (hA : N ∣ A) (hD : N ∣ D) :
    ∃ H : Matrix (Fin 2) (Fin 2) R,
      star (shearNumerator N Z) * !![(A : R), (B : R); (B : R), (D : R)] *
        shearNumerator N Z = N • H := by
  obtain ⟨k, hk⟩ := hA
  obtain ⟨l, hl⟩ := hD
  refine ⟨!![(k : R) + star Z * ((l : R) * Z), (B : R) + star Z * (D : R);
             (B : R) + (D : R) * Z, (D : R) * (N : R)], ?_⟩
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply, zsmul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [shearNumerator, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · have shift : star Z * ((N : R) * (l : R)) * Z =
        (N : R) * (star Z * ((l : R) * Z)) := by
      rw [← mul_assoc (star Z) (N : R), ← Int.cast_comm N (star Z)]
      simp only [mul_assoc]
    rw [add_mul, hk, hl, Int.cast_mul, Int.cast_mul, shift, mul_add,
      Int.cast_comm B Z, hZ, neg_mul]
    abel
  · exact (Int.cast_comm N _).symm
  · rw [mul_add, mul_assoc]
  · exact mul_assoc _ _ _

/-- The block numerator of the transformation on the fourth power.
Here R can itself be the ring of two-by-two matrices over the endomorphism ring. -/
def polarNumerator (p a c : ℤ) (Z : R) : Matrix (Fin 2) (Fin 2) R :=
  scalarFactor R a c (1 + a * c) * shearNumerator (p ^ 2) Z

theorem polarNumerator_gram (p a c : ℤ) (Z : R) (hZ : star Z = -Z)
    (ha : p ^ 2 ∣ a ^ 2 + 1) (hc : p ^ 2 ∣ 2 * a * c + 1) :
    ∃ H : Matrix (Fin 2) (Fin 2) R,
      star (polarNumerator p a c Z) * polarNumerator p a c Z = (p ^ 2) • H := by
  have hD : p ^ 2 ∣ c * c + (1 + a * c) * (1 + a * c) := by
    rw [show c * c + (1 + a * c) * (1 + a * c) =
        (2 * a * c + 1) + c ^ 2 * (a ^ 2 + 1) by ring]
    exact dvd_add hc (dvd_mul_of_dvd_right ha _)
  have hA : p ^ 2 ∣ 1 + a * a := by rw [add_comm, ← pow_two]; exact ha
  unfold polarNumerator
  rw [star_mul, ← mul_assoc, mul_assoc (star (shearNumerator (p ^ 2) Z)),
    scalarFactor_gram]
  exact shearNumerator_gram _ _ _ _ Z hZ hA hD

/-- For the actual four-by-four numerator, expressed in two-by-two blocks,
the quotient of its Gram matrix by p² has integral entries. -/
theorem fourthPower_gram_integral (p a c : ℤ) (z : R)
    (ha : p ^ 2 ∣ a ^ 2 + 1) (hc : p ^ 2 ∣ 2 * a * c + 1) :
    ∃ H : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R),
      star (polarNumerator p a c (skewBlock z)) * polarNumerator p a c (skewBlock z) =
        (p ^ 2) • H :=
  polarNumerator_gram p a c _ (skewBlock_star z) ha hc

end Q473.Polar
