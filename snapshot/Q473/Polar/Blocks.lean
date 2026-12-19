import Q473.Polar.Inverse
import Q473.Polar.Matrix

/-! Identify the integral block matrix with its action on pairs of module elements. -/

namespace Q473.Polar

open scoped Matrix.Module

variable {R X : Type*} [Ring R] [AddCommGroup X] [Module R X]

def blockColumn (u : X × X) : Fin 2 → X := ![u.1, u.2]

theorem scalarFactor_smul (a c : ℤ) (u : X × X) :
    scalarFactor R a c (1 + a * c) • blockColumn u = blockColumn (polarMix a c u) := by
  funext i
  rw [Matrix.Module.smul_apply, Fin.sum_univ_two, polarMix_apply]
  fin_cases i
  · change (1 : R) • u.1 + (c : R) • u.2 = u.1 + c • u.2
    rw [one_smul, Int.cast_smul_eq_zsmul]
  · change (a : R) • u.1 + ((1 + a * c : ℤ) : R) • u.2 =
      u.2 + a • (u.1 + c • u.2)
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, add_smul, one_smul,
      mul_smul, smul_add]
    abel

theorem shearNumerator_smul (p : ℕ) (Z : R) (u : X × X) :
    shearNumerator ((p : ℤ) ^ 2) Z • blockColumn u =
      blockColumn (polarCore p (DistribSMul.toAddMonoidHom X Z) u) := by
  funext i
  rw [Matrix.Module.smul_apply, Fin.sum_univ_two, polarCore_apply]
  fin_cases i
  · change (1 : R) • u.1 + (0 : R) • u.2 = u.1
    rw [one_smul, zero_smul, add_zero]
  · change Z • u.1 + (((p : ℤ) ^ 2 : ℤ) : R) • u.2 = Z • u.1 + (p ^ 2) • u.2
    rw [Int.cast_smul_eq_zsmul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ]

/-- The matrix whose Gram matrix was computed acts by the same numerator
used in the lattice calculation. The coefficient ring need not be commutative. -/
theorem polarNumerator_smul (p : ℕ) (a c : ℤ) (Z : R) (u : X × X) :
    polarNumerator (p : ℤ) a c Z • blockColumn u =
      blockColumn (polarNum p a c (DistribSMul.toAddMonoidHom X Z) u) := by
  unfold polarNumerator
  rw [mul_smul, shearNumerator_smul, scalarFactor_smul]
  rfl

/-- On the regular left module the action is ordinary multiplication by a column. -/
theorem polarNumerator_mulVec (p : ℕ) (a c : ℤ) (Z : R) (u : R × R) :
    (polarNumerator (p : ℤ) a c Z).mulVec (blockColumn u) =
      blockColumn (polarNum p a c (AddMonoidHom.mulLeft Z) u) :=
  polarNumerator_smul p a c Z u

/-- The rational map in the intersection formula, with its denominator cleared. -/
theorem polarT_blockColumn [Module ℚ X] {p : ℕ} (hp : p ≠ 0)
    (a c : ℤ) (Z : R) (u : X × X) :
    polarNumerator (p : ℤ) a c Z • blockColumn u =
      blockColumn (p • polarT hp a c (DistribSMul.toAddMonoidHom X Z) u) := by
  rw [polarT_clear, polarNumerator_smul]

/-- The column producing the additional primitive class in the intersection quotient. -/
theorem skewBlock_primitive_column [StarRing R] (z : R) :
    skewBlock z • ![(0 : R), -1] = ![-z, 0] := by
  funext i
  rw [Matrix.Module.smul_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [skewBlock, smul_eq_mul]

/-- The same numerator on four coordinates simultaneously has integral Gram
quotient and a two-sided inverse numerator. Columns are grouped into two pairs. -/
theorem fourthPower_gram_and_inverse [StarRing R] (p : ℕ) (a c : ℤ) (z : R)
    (ha : (p : ℤ) ^ 2 ∣ a ^ 2 + 1) (hc : (p : ℤ) ^ 2 ∣ 2 * a * c + 1) :
    (∃ H : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R),
      star (polarNumerator (p : ℤ) a c (skewBlock z)) *
        polarNumerator (p : ℤ) a c (skewBlock z) = ((p : ℤ) ^ 2) • H) ∧
    ∃ num inv : ((Fin 2 → R) × (Fin 2 → R)) →+ ((Fin 2 → R) × (Fin 2 → R)),
      ∀ u, polarNumerator (p : ℤ) a c (skewBlock z) • blockColumn u = blockColumn (num u) ∧
        num (inv u) = (p ^ 2) • u ∧ inv (num u) = (p ^ 2) • u := by
  refine ⟨fourthPower_gram_integral _ _ _ z ha hc,
    polarNum p a c (DistribSMul.toAddMonoidHom (Fin 2 → R) (skewBlock z)),
    polarInvNum p a c (DistribSMul.toAddMonoidHom (Fin 2 → R) (skewBlock z)), ?_⟩
  intro u
  exact ⟨polarNumerator_smul p a c (skewBlock z) u, polarNum_invNum _ _ _ _ u,
    polarInvNum_num _ _ _ _ u⟩

end Q473.Polar
