import Mathlib.NumberTheory.NumberField.Discriminant.Defs

namespace Q473Plus.Effect.FiniteProof
open Module NumberField

theorem absoluteDisc_le_basisDisc {L : Type} [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ L) (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(NumberField.discr L : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let c := b.reindex (b.indexEquiv (integralBasis L))
  have hc : ∀ j, IsIntegral ℤ (c j) := by
    intro j
    unfold c
    rw [Basis.reindex_apply]
    exact hb _
  have hd : IsIntegral ℤ ((integralBasis L).toMatrix c).det := by
    apply IsIntegral.det
    intro i j
    rw [Basis.toMatrix_apply]
    let x : 𝓞 L := ⟨c j, hc j⟩
    change IsIntegral ℤ ((integralBasis L).repr (algebraMap (𝓞 L) L x) i)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hd
  have he : Algebra.discr ℚ b = (r : ℚ) ^ 2 * (NumberField.discr L : ℚ) := by
    have ht := Algebra.discr_of_matrix_vecMul (integralBasis L) ((integralBasis L).toMatrix c)
    rw [Basis.toMatrix_map_vecMul, ← hr, ← NumberField.coe_discr] at ht
    unfold c at ht
    rw [Basis.coe_reindex, Algebra.discr_reindex] at ht
    exact ht
  have hn : r ≠ 0 := by
    intro h
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [he, h]
    simp
  have hs : (1 : ℤ) ≤ r ^ 2 := by
    have hpos : 0 < r ^ 2 := sq_pos_of_ne_zero hn
    exact Int.add_one_le_of_lt hpos
  have hq : (1 : ℚ) ≤ (r : ℚ) ^ 2 := by exact_mod_cast hs
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg (r : ℚ))]
  exact le_mul_of_one_le_left (abs_nonneg _) hq

#print axioms absoluteDisc_le_basisDisc
end Q473Plus.Effect.FiniteProof
