import Mathlib

namespace Q473Plus.Lie.Greenberg
open MvPolynomial
variable {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ]

noncomputable def firstOrder (x v : σ → R) (f : MvPolynomial σ ℤ) : R :=
  ∑ i, eval₂Hom (Int.castRingHom R) x (pderiv i f) * v i

theorem firstOrder_add (x v : σ → R) (f g : MvPolynomial σ ℤ) :
    firstOrder x v (f + g) = firstOrder x v f + firstOrder x v g := by
  simp only [firstOrder, map_add, add_mul, Finset.sum_add_distrib]

theorem firstOrder_mul_X (x v : σ → R) (f : MvPolynomial σ ℤ) (j : σ) :
    firstOrder x v (f * X j) =
      firstOrder x v f * x j + eval₂Hom (Int.castRingHom R) x f * v j := by
  unfold firstOrder
  have he (i : σ) :
      eval₂Hom (Int.castRingHom R) x (pderiv i (f * X j)) * v i =
        eval₂Hom (Int.castRingHom R) x (pderiv i f) * v i * x j +
          if i = j then eval₂Hom (Int.castRingHom R) x f * v i else 0 := by
    by_cases hij : i = j
    · subst i
      simp [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply] <;> ring
    · simp [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        hij, Ne.symm hij] <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  simp

theorem firstOrder_dvd (p : R) (s : ℕ) (x v : σ → R)
    (hv : ∀ i, p ^ s ∣ v i) (f : MvPolynomial σ ℤ) :
    p ^ s ∣ firstOrder x v f := by
  unfold firstOrder
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_right (hv i) _

theorem mv_taylor_dvd (p : R) (s : ℕ) (x v : σ → R)
    (hv : ∀ i, p ^ s ∣ v i) (f : MvPolynomial σ ℤ) :
    p ^ (2 * s) ∣
      eval₂Hom (Int.castRingHom R) (x + v) f -
      eval₂Hom (Int.castRingHom R) x f - firstOrder x v f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [firstOrder]
  | add f g hf hg =>
      rw [map_add, map_add, firstOrder_add]
      convert dvd_add hf hg using 1
      ring
  | mul_X f j hf =>
      rw [map_mul, map_mul, firstOrder_mul_X]
      have hcross : p ^ (2 * s) ∣ firstOrder x v f * v j := by
        rw [two_mul, pow_add]
        exact mul_dvd_mul (firstOrder_dvd p s x v hv f) (hv j)
      have hterm := dvd_mul_of_dvd_left hf (x j + v j)
      have hd := dvd_add hterm hcross
      rw [show eval₂Hom (Int.castRingHom R) (x + v) (X j) = x j + v j by simp,
        show eval₂Hom (Int.castRingHom R) x (X j) = x j by simp]
      convert hd using 1 <;> ring

end Q473Plus.Lie.Greenberg
