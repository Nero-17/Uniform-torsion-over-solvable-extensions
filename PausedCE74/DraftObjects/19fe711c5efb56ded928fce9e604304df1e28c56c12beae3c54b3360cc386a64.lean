import K01
import DerivedRemainders50

namespace Q473Plus.Lie.Grid.Model
open scoped Matrix
variable {p k : ℕ} [Fact p.Prime]

theorem integral_saturated50
    (ι : Matrix (Fin k) (Fin k) ℤ_[p] →ₗ[ℤ_[p]] Matrix (Fin k) (Fin k) ℚ_[p])
    (L : Submodule ℚ_[p] (Matrix (Fin k) (Fin k) ℚ_[p]))
    (x : Matrix (Fin k) (Fin k) ℤ_[p]) (n : ℕ)
    (hx : ι ((p : ℤ_[p]) ^ n • x) ∈ L) : ι x ∈ L := by
  rw [map_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow] at hx
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero n hp), one_smul] using
    L.smul_mem (((p : ℚ_[p]) ^ n)⁻¹) hx

theorem integral_index_loss50
    (ι : Matrix (Fin k) (Fin k) ℤ_[p] →ₗ[ℤ_[p]] Matrix (Fin k) (Fin k) ℚ_[p])
    (L : Submodule ℚ_[p] (Matrix (Fin k) (Fin k) ℚ_[p]))
    (P : Submodule ℤ_[p] (Matrix (Fin k) (Fin k) ℤ_[p]))
    (a n : ℕ)
    (index : Nat.card (((L.restrictScalars ℤ_[p]).comap ι) ⧸
      P.comap ((L.restrictScalars ℤ_[p]).comap ι).subtype) = p ^ a)
    (e : Matrix (Fin k) (Fin k) ℤ_[p]) (he : ι e ∈ L)
    (deep : ∃ x, e = (p : ℤ_[p]) ^ (n + a) • x) :
    ∃ y ∈ P, e = (p : ℤ_[p]) ^ n • y := by
  obtain ⟨x, rfl⟩ := deep
  let S := (L.restrictScalars ℤ_[p]).comap ι
  let z : S := ⟨x, integral_saturated50 ι L x (n+a) he⟩
  have hz := AddSubgroup.index_nsmul_mem (P.comap S.subtype).toAddSubgroup z
  have hi : (P.comap S.subtype).toAddSubgroup.index = p ^ a := index
  rw [hi] at hz
  refine ⟨(p : ℤ_[p]) ^ a • x, ?_, ?_⟩
  · rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact hz
  · rw [pow_add, mul_smul]

end Q473Plus.Lie.Grid.Model
