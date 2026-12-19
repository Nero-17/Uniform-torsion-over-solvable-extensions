import Mathlib

noncomputable section
namespace Q473.PolarBridge
open Matrix Polynomial

variable {R ι : Type} [Ring R] [Fintype ι] [DecidableEq ι]

/-- If a polynomial with unit constant term kills an element in an
arbitrary ring, the remaining coefficients give a two-sided inverse. -/
theorem unit_of_annihilating (x : R) (p : ℤ[X]) (hp : aeval x p = 0)
    (h : IsUnit (p.coeff 0)) : IsUnit x := by
  have hv : IsUnit (-(algebraMap ℤ R (p.coeff 0))) := (h.map (algebraMap ℤ R)).neg
  obtain ⟨v, h₁, h₂⟩ := isUnit_iff_exists.mp hv
  have hx : x * aeval x p.divX = -(algebraMap ℤ R (p.coeff 0)) := by
    have he := congrArg (aeval x) (X_mul_divX_add p)
    rw [map_add, map_mul, aeval_X, aeval_C, hp] at he
    exact eq_neg_of_add_eq_zero_left he
  have hy : aeval x p.divX * x = -(algebraMap ℤ R (p.coeff 0)) := by
    have he := congrArg (aeval x) (divX_mul_X_add p)
    rw [map_add, map_mul, aeval_X, aeval_C, hp] at he
    exact eq_neg_of_add_eq_zero_left he
  apply isUnit_iff_exists_and_exists.mpr
  constructor
  · exact ⟨aeval x p.divX * v, by rw [← mul_assoc, hx, h₁]⟩
  · exact ⟨v * aeval x p.divX, by rw [mul_assoc, hy, h₂]⟩

/-- A determinant computed in orthonormal coordinates detects units
of an integral order. The inverse polynomial lies in the order itself. -/
theorem unit_of_real_det (ρ : R →+* Matrix ι ι ℝ) (faithful : Function.Injective ρ)
    (x : R) (A : Matrix ι ι ℤ) (B C : Matrix ι ι ℝ)
    (inv : C * B = 1) (conj : ρ x = B * A.map (algebraMap ℤ ℝ) * C)
    (det : (ρ x).det = 1) : IsUnit x := by
  have poly : (ρ x).charpoly = A.charpoly.map (algebraMap ℤ ℝ) := by
    rw [conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, inv, Matrix.one_mul,
      Matrix.charpoly_map]
  have hdet : A.det = 1 := by
    have h : algebraMap ℤ ℝ A.det = 1 := by
      rw [RingHom.map_det]
      rw [conj, det_mul, det_mul, mul_comm B.det, mul_assoc, mul_comm B.det,
        ← det_mul, inv, det_one, mul_one] at det
      exact det
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_one]
    exact h
  apply unit_of_annihilating x A.charpoly
  · apply faithful
    change ρ.toIntAlgHom (aeval x A.charpoly) = ρ 0
    rw [← Polynomial.aeval_algHom_apply, RingHom.toIntAlgHom_apply, map_zero,
      ← Polynomial.aeval_map_algebraMap ℝ, ← poly, Matrix.aeval_self_charpoly]
  · apply isUnit_of_dvd_one
    exact ⟨(-1) ^ Fintype.card ι, by rw [mul_comm, ← Matrix.det_eq_sign_charpoly_coeff, hdet]⟩

end Q473.PolarBridge
end
