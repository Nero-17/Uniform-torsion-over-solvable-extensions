import Mathlib
namespace Q473.Kummer473
theorem markedConormal2548 {R : Type*} [CommRing R] (I J : Ideal R) (E : R)
    (hIJ : I ≤ J) (hc : 1 - E ∈ J) (hm : Ideal.span {E} * J ≤ I)
    (n : ℕ) :
    (∀ a ∈ J ^ n, ∃ b ∈ I ^ n, a - b ∈ J ^ (n + 1)) ∧
    (∀ a ∈ I ^ n, a ∈ J ^ (n + 1) ↔ a ∈ I ^ n * J) := by
  have hpow : Ideal.span {E ^ n} * J ^ n ≤ I ^ n := by
    rw [← Ideal.span_singleton_pow, ← mul_pow]
    exact pow_le_pow_left₀ bot_le hm n
  have he : 1 - E ^ n ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hc
    rw [map_sub, map_one] at h
    rw [map_sub, map_one, map_pow, ← sub_eq_zero.mp h, one_pow, sub_self]
  constructor
  · intro a ha
    refine ⟨E ^ n * a, hpow (Ideal.mul_mem_mul (Ideal.subset_span
      (Set.mem_singleton _)) ha), ?_⟩
    rw [show a - E ^ n * a = (1 - E ^ n) * a by rw [sub_mul, one_mul], pow_succ']
    exact Ideal.mul_mem_mul he ha
  · intro a ha
    constructor
    · intro h
      have h' : Ideal.span {E ^ n} * J ^ (n + 1) ≤ I ^ n * J := by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul' hpow le_rfl
      have hb : E ^ n * a ∈ I ^ n * J :=
        h' (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) h)
      have hd := (I ^ n * J).add_mem hb (Ideal.mul_mem_mul ha he)
      rw [show E ^ n * a + a * (1 - E ^ n) = a by ring] at hd
      exact hd
    · intro h
      rw [pow_succ]
      exact (show I ^ n * J ≤ J ^ n * J from
        mul_le_mul' (pow_le_pow_left₀ bot_le hIJ n) le_rfl) h
end Q473.Kummer473
