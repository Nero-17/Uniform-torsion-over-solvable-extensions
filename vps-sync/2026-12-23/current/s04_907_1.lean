import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.FieldTheory.PrimitiveElement

open NumberField IntermediateField
open scoped nonZeroDivisors

namespace Q473.CE74.R907

theorem integralGenerator (K : Type*) [Field K] [NumberField K] :
    ∃ p : PowerBasis ℚ K, IsIntegral ℤ p.gen := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨⟨y, b⟩, hb⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) x
  change x * algebraMap (𝓞 K) K b.val = algebraMap (𝓞 K) K y at hb
  obtain ⟨n, hn, he⟩ := b.property
  rw [← he, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K,
    IsScalarTower.algebraMap_apply ℤ ℚ K] at hb
  have hn0 : n ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hn
  have hq : algebraMap ℤ ℚ n ≠ 0 := by
    simpa using (show (n : ℚ) ≠ 0 by exact_mod_cast hn0)
  have hy : ℚ⟮(y : K)⟯ = ⊤ := by
    change ℚ⟮algebraMap (𝓞 K) K y⟯ = ⊤
    rw [← hb, adjoin_simple_mul_algebraMap x _ hq, hx]
  refine ⟨PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsSeparable.isIntegral ℚ (y : K)) hy, ?_⟩
  rw [PowerBasis.ofAdjoinSimpleEqTop_gen]
  exact y.property

theorem traceDeterminant (K : Type*) [Field K] [NumberField K] :
    ∃ (p : PowerBasis ℚ K) (d : ℤ) (D : ℕ),
      IsIntegral ℤ p.gen ∧
      algebraMap ℤ ℚ d = (Algebra.traceMatrix ℚ p.basis).det ∧
      d ≠ 0 ∧ D = d.natAbs ∧ 0 < D := by
  obtain ⟨p, hp⟩ := integralGenerator K
  have hi : IsIntegral ℤ (Algebra.discr ℚ p.basis) := by
    apply Algebra.discr_isIntegral
    intro i
    rw [p.basis_eq_pow]
    exact hp.pow _
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have hn : d ≠ 0 := by
    intro h
    apply Algebra.discr_not_zero_of_basis ℚ p.basis
    rw [← hd, h, map_zero]
  exact ⟨p, d, d.natAbs, hp, hd, hn, rfl, Int.natAbs_pos.mpr hn⟩

end Q473.CE74.R907
