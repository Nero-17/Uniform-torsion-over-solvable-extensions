import Mathlib

namespace Q473.CE74.Extension2353B

variable {T A : Type*} [AddCommGroup T] [AddCommGroup A]
    (ι : T →+ A) (hi : Function.Injective ι)

include hi in
theorem exact_order (x : T) : addOrderOf (ι x) = addOrderOf x := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply hi
    rw [map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

include hi in
theorem support (P : ℕ → ℕ → ℕ) (g d : ℕ)
    (prime : ∀ y : A, addOrderOf y ≠ 0 → ∀ p : ℕ, p.Prime →
      p ∣ addOrderOf y → p ≤ P g d)
    (torsion : ∀ x : T, addOrderOf x ≠ 0) (x : T) :
    ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 ∧
      n.primeFactors ⊆ (Finset.range (P g d + 1)).filter Nat.Prime := by
  refine ⟨addOrderOf x, torsion x, addOrderOf_nsmul_eq_zero x, ?_⟩
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have he := exact_order ι hi x
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), h⟩
  apply prime (ι x) (by rw [he]; exact torsion x) p h
  rw [he]
  exact Nat.dvd_of_mem_primeFactors hp

end Q473.CE74.Extension2353B
