import Q473.PolarBridge.Isometry
import Q473.PolarBridge.Shear

/-! Intertwine the explicit rational transformation with its real homology
matrix on columns of endomorphisms. -/

namespace Q473.PolarBridge

open Matrix Q473.Polar

variable {ι κ A : Type*} [Fintype ι] [DecidableEq ι] [NormedRing A] [Algebra ℚ A] {P : ℕ}

/-- Stack two columns while retaining additivity over the integers. -/
def stackPair {B : Type*} [AddCommGroup B] (φ : B →+ Matrix ι κ ℝ) :
    (B × B) →+ Matrix (ι ⊕ ι) κ ℝ where
  toFun u := rowPair (φ u.1) (φ u.2)
  map_zero' := by ext i j; cases i <;> simp [rowPair]
  map_add' u v := by ext i j; cases i <;> simp [rowPair]

theorem stackPair_apply {B : Type*} [AddCommGroup B] (φ : B →+ Matrix ι κ ℝ) (u : B × B) :
    stackPair φ u = rowPair (φ u.1) (φ u.2) := rfl

theorem stackPair_mix {B : Type*} [AddCommGroup B] (φ : B →+ Matrix ι κ ℝ)
    (a c : ℤ) (u : B × B) :
    stackPair φ (polarMix a c u) = realPolarMix ι (a : ℝ) (c : ℝ) * stackPair φ u := by
  rw [polarMix_apply, realPolarMix_eq, Matrix.mul_assoc, stackPair_apply, stackPair_apply,
    fromBlocks_rowPair, fromBlocks_rowPair]
  simp only [map_add, map_zsmul, Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul,
    zero_add, add_zero, Int.cast_smul_eq_zsmul]
  rw [add_comm (φ u.2)]

theorem stackPair_core {B : Type*} [AddCommGroup B] (φ : B →+ Matrix ι κ ℝ)
    (Z : B →+ B) (D : Matrix ι ι ℝ) (hZ : ∀ u, φ (Z u) = D * φ u)
    (p : ℕ) (u : B × B) :
    stackPair φ (polarCore p Z u) =
      fromBlocks 1 0 D ((p : ℝ) ^ 2 • (1 : Matrix ι ι ℝ)) * stackPair φ u := by
  rw [polarCore_apply, stackPair_apply, stackPair_apply, fromBlocks_rowPair]
  simp only [map_add, map_nsmul, hZ, Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul,
    add_zero, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem stackPair_polarT {B : Type*} [AddCommGroup B] [Module ℚ B]
    (φ : B →+ Matrix ι κ ℝ) (Z : B →+ B) (D : Matrix ι ι ℝ)
    (hZ : ∀ u, φ (Z u) = D * φ u) {p : ℕ} (hp : p ≠ 0) (a c : ℤ) (u : B × B) :
    stackPair φ (polarT hp a c Z u) =
      realPolarMatrix (p : ℝ) (a : ℝ) (c : ℝ) D * stackPair φ u := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have scaled : (p : ℝ) • realPolarMatrix (p : ℝ) (a : ℝ) (c : ℝ) D =
      realPolarMix ι (a : ℝ) (c : ℝ) *
        fromBlocks 1 0 D ((p : ℝ) ^ 2 • (1 : Matrix ι ι ℝ)) := by
    rw [realPolarMatrix, ← mul_smul_comm, fromBlocks_smul, Matrix.mul_assoc,
      fromBlocks_multiply]
    simp only [smul_zero, smul_smul, mul_inv_cancel₀ hpR, one_smul, mul_zero,
      zero_mul, one_mul, mul_one, zero_add, add_zero, pow_two]
  have h : (p : ℝ) • stackPair φ (polarT hp a c Z u) =
      (p : ℝ) • (realPolarMatrix (p : ℝ) (a : ℝ) (c : ℝ) D * stackPair φ u) := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, polarT_clear, polarNum, AddMonoidHom.comp_apply,
      stackPair_mix, stackPair_core φ Z D hZ, ← Matrix.mul_assoc, ← Matrix.smul_mul,
      scaled]
  simpa only [inv_smul_smul₀ hpR] using congrArg (fun M => (p : ℝ)⁻¹ • M) h

theorem endColumn_fourT (ρ : A →+* Matrix ι ι ℝ) (Z : (A × A) →+ (A × A))
    (D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (hZ : ∀ u, stackPair ρ.toAddMonoidHom (Z u) = D * stackPair ρ.toAddMonoidHom u)
    (s : PolarPrime P) (x : Fin 4 → A) :
    endColumn ρ (fourT Z s x) =
      realPolarMatrix (s.p : ℝ) (s.a : ℝ) (s.c : ℝ) D * endColumn ρ x := by
  rw [fourT_apply]
  exact stackPair_polarT (stackPair ρ.toAddMonoidHom) Z D hZ s.prime.ne_zero s.a s.c
    ((pairEquiv A).symm x)

theorem stackPair_skewBlock [StarRing A] (ρ : A →+* Matrix ι ι ℝ) (z : A) (u : A × A) :
    stackPair ρ.toAddMonoidHom (z * u.2, -star z * u.1) =
      blockRealization ρ (skewBlock z) * stackPair ρ.toAddMonoidHom u := by
  change rowPair (ρ (z * u.2)) (ρ (-star z * u.1)) =
    fromBlocks (ρ 0) (ρ z) (ρ (-star z)) (ρ 0) * rowPair (ρ u.1) (ρ u.2)
  rw [fromBlocks_rowPair, map_zero, Matrix.zero_mul, Matrix.zero_mul, zero_add,
    add_zero, map_mul, map_mul]

end Q473.PolarBridge
