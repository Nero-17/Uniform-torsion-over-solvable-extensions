import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.PrimitiveElement

theorem Q473.integral_primitive_element (L : Type*) [Field L] [NumberField L] :
    ∃ x : L, IsIntegral ℤ x ∧ IntermediateField.adjoin ℚ ({x} : Set L) = ⊤ := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ L
  let : Algebra.IsAlgebraic ℤ ℚ := by
    constructor
    intro q
    exact (IsAlgebraic.iff_exists_smul_integral).mpr
      ⟨(q.den : ℤ), by exact_mod_cast q.den_ne_zero, by
        rw [zsmul_eq_mul, Int.cast_natCast, Rat.den_mul_eq_num]
        change IsIntegral ℤ (algebraMap ℤ ℚ q.num)
        apply isIntegral_algebraMap⟩
  obtain ⟨n, hn, hi⟩ := IsAlgebraic.exists_integral_multiple ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).restrictScalars ℤ)
  rw [zsmul_eq_mul] at hi
  refine ⟨_, hi, top_unique ?_⟩
  rw [← ha, IntermediateField.adjoin_le_iff]
  exact Set.singleton_subset_iff.mpr (by
    have hn' : (n : L) ≠ 0 := by exact_mod_cast hn
    have hm := IntermediateField.mem_adjoin_simple_self ℚ ((n : L) * a)
    have h := div_mem hm (intCast_mem _ n)
    rw [mul_div_cancel_left₀ a hn'] at h
    exact h)
