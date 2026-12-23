import Mathlib

namespace Q473.Polar1361
open Matrix
open scoped Matrix

variable {k n : Type*} [Field k] [Fintype n] [DecidableEq n]

theorem three_factors (a c p : k) (hp : p ≠ 0) (Z : Matrix n n k) :
    let I : Matrix n n k := 1
    let A := fromBlocks I (c • I) (a • I) ((1 + a*c) • I)
    let B := fromBlocks I 0 Z I
    let D := fromBlocks (p⁻¹ • I) (0 : Matrix n n k) 0 (p • I)
    A.det = 1 ∧ B.det = 1 ∧ D.det = 1 ∧ (A * B * D).det = 1 := by
  intro I A B D
  have ha : A.det = 1 := by
    unfold A I
    rw [det_fromBlocks_one₁₁, add_smul, one_smul, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, add_sub_cancel_right, det_one]
  have hb : B.det = 1 := by
    unfold B I
    rw [det_fromBlocks_zero₁₂, det_one, one_mul]
  have hd : D.det = 1 := by
    unfold D I
    rw [det_fromBlocks_zero₁₂, det_smul, det_smul, det_one, mul_one, mul_one,
      ← mul_pow, inv_mul_cancel₀ hp, one_pow]
  exact ⟨ha, hb, hd, by rw [det_mul, det_mul, ha, hb, hd, one_mul, one_mul]⟩

theorem pullback [LinearOrder k] [IsStrictOrderedRing k]
    (T adj μ J : Matrix n n k) (p : k)
    (hT : T.det = 1) (hu : μ.det = 1)
    (ha : μ * adj = Tᵀ * μ) (hc : T * J = J * T)
    (pos : ∀ x : n → k, x ≠ 0 → 0 < x ⬝ᵥ (μ *ᵥ (J *ᵥ x))) :
    let R := μ * (adj * T)
    R = Tᵀ * μ * T ∧ R.det = 1 ∧
    (∀ x : n → k, x ≠ 0 → 0 < x ⬝ᵥ (R *ᵥ (J *ᵥ x))) ∧
    (p • (1 : Matrix n n k))ᵀ * R * (p • (1 : Matrix n n k)) =
      (p • T)ᵀ * μ * (p • T) := by
  intro R
  have hr : R = Tᵀ * μ * T := by unfold R; rw [← Matrix.mul_assoc, ha]
  refine ⟨hr, by rw [hr, det_mul, det_mul, det_transpose, hT, hu, one_mul, one_mul], ?_, ?_⟩
  · intro x hx
    have hn : T *ᵥ x ≠ 0 := by
      intro h
      apply hx
      apply Matrix.mulVec_injective_of_det_ne_zero (M := T) (by rw [hT]; exact one_ne_zero)
      rw [h, mulVec_zero]
    rw [hr, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      mulVec_mulVec x T J, hc, ← mulVec_mulVec]
    exact pos _ hn
  · rw [hr, transpose_smul, transpose_one, transpose_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]

end Q473.Polar1361
