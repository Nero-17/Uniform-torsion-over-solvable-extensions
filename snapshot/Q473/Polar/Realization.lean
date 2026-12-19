import Q473.Polar.Determinant
import Q473.Polar.Matrix

/-! A real representation taking the involution to transpose takes the
integral Gram quotient to the positive definite matrix of determinant one. -/

namespace Q473.Polar

open Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- Realize a matrix of order two by its four equally sized real blocks. -/
noncomputable def blockRealization (ρ : R →+* Matrix ι ι ℝ) :
    Matrix (Fin 2) (Fin 2) R →+* Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ where
  toFun M := fromBlocks (ρ (M 0 0)) (ρ (M 0 1)) (ρ (M 1 0)) (ρ (M 1 1))
  map_one' := by simp [Matrix.one_apply]
  map_zero' := by simp
  map_add' A B := by simp only [Matrix.add_apply, map_add, fromBlocks_add]
  map_mul' A B := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, fromBlocks_multiply]

variable (ρ : R →+* Matrix ι ι ℝ)

theorem blockRealization_star [StarRing R] (hρ : ∀ x, ρ (star x) = (ρ x)ᵀ)
    (M : Matrix (Fin 2) (Fin 2) R) :
    blockRealization ρ (star M) = (blockRealization ρ M)ᵀ := by
  change fromBlocks (ρ ((star M) 0 0)) (ρ ((star M) 0 1))
      (ρ ((star M) 1 0)) (ρ ((star M) 1 1)) =
    (fromBlocks (ρ (M 0 0)) (ρ (M 0 1)) (ρ (M 1 0)) (ρ (M 1 1)))ᵀ
  simp only [Matrix.star_apply, hρ, fromBlocks_transpose]

private theorem realize_intCast (n : ℤ) :
    ρ (n : R) = (n : ℝ) • (1 : Matrix ι ι ℝ) := by
  rw [map_intCast, Int.cast_smul_eq_zsmul, zsmul_eq_mul, mul_one]

theorem blockRealization_scalarFactor (a c : ℤ) :
    blockRealization ρ (scalarFactor R a c (1 + a * c)) =
      realPolarMix ι (a : ℝ) (c : ℝ) := by
  change fromBlocks (ρ 1) (ρ (c : R)) (ρ (a : R)) (ρ ((1 + a * c : ℤ) : R)) = _
  rw [map_one, realize_intCast ρ c, realize_intCast ρ a, realize_intCast ρ (1 + a * c),
    Int.cast_add, Int.cast_one, Int.cast_mul] <;> rfl

theorem blockRealization_shearNumerator (p : ℤ) (Z : R) :
    blockRealization ρ (shearNumerator (p ^ 2) Z) =
      fromBlocks 1 0 (ρ Z) ((p : ℝ) ^ 2 • (1 : Matrix ι ι ℝ)) := by
  change fromBlocks (ρ 1) (ρ 0) (ρ Z) (ρ ((p ^ 2 : ℤ) : R)) = _
  rw [map_one, map_zero, realize_intCast ρ (p ^ 2), Int.cast_pow]

theorem blockRealization_polarNumerator {p : ℤ} (hp : p ≠ 0) (a c : ℤ) (Z : R) :
    blockRealization ρ (polarNumerator p a c Z) =
      (p : ℝ) • realPolarMatrix (p : ℝ) (a : ℝ) (c : ℝ) (ρ Z) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [polarNumerator, map_mul, blockRealization_scalarFactor, blockRealization_shearNumerator,
    realPolarMatrix, ← mul_smul_comm, fromBlocks_smul, mul_assoc, fromBlocks_multiply]
  simp only [smul_zero, smul_smul, mul_inv_cancel₀ hpR, one_smul, mul_zero, zero_mul,
    one_mul, mul_one, zero_add, add_zero, pow_two]

variable [StarRing R]

/-- Clearing the denominator in the real representation gives exactly
the Gram matrix of the rational transformation. -/
theorem blockRealization_gram (hρ : ∀ x, ρ (star x) = (ρ x)ᵀ)
    {p : ℤ} (hp : p ≠ 0) (a c : ℤ) (Z : R) (H : Matrix (Fin 2) (Fin 2) R)
    (h : star (polarNumerator p a c Z) * polarNumerator p a c Z = (p ^ 2) • H) :
    blockRealization ρ H =
      (realPolarMatrix (p : ℝ) (a : ℝ) (c : ℝ) (ρ Z))ᵀ *
        realPolarMatrix (p : ℝ) (a : ℝ) (c : ℝ) (ρ Z) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have e := congrArg (blockRealization ρ) h
  rw [map_mul, blockRealization_star ρ hρ, blockRealization_polarNumerator ρ hp,
    map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, transpose_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← pow_two] at e
  have hcancel := congrArg (fun M => ((p : ℝ) ^ 2)⁻¹ • M) e.symm
  simpa only [inv_smul_smul₀ (pow_ne_zero 2 hpR)] using hcancel

/-- The fourth-power construction in the endomorphism ring and on homology,
with a single witness for integrality, positivity and determinant. -/
theorem fourthPower_realization (hρ : ∀ x, ρ (star x) = (ρ x)ᵀ)
    {p : ℤ} (hp : p ≠ 0) (a c : ℤ) (z : R)
    (ha : p ^ 2 ∣ a ^ 2 + 1) (hc : p ^ 2 ∣ 2 * a * c + 1) :
    ∃ H : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R),
      star (polarNumerator p a c (skewBlock z)) * polarNumerator p a c (skewBlock z) =
        (p ^ 2) • H ∧
      (blockRealization (blockRealization ρ) H).PosDef ∧
      (blockRealization (blockRealization ρ) H).det = 1 := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨H, hH⟩ := fourthPower_gram_integral p a c z ha hc
  refine ⟨H, hH, ?_⟩
  rw [blockRealization_gram (blockRealization ρ) (blockRealization_star ρ hρ)
    hp a c (skewBlock z) H hH]
  exact ⟨realPolarGram_posDef hpR _ _ _, realPolarGram_det hpR _ _ _⟩

end Q473.Polar
