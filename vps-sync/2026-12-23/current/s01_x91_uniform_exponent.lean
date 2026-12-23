import Mathlib

namespace Q473.CE74.UniformExponent91

theorem uniform_exponent {I : Type*} (b L : I → ℤ) (q a : I → ℕ)
    (hL : ∀ i, 0 < L i) :
    ∃ r : I → ℤ, (∀ i, b i < r i) ∧ ∀ i (h : ℕ),
      let bit : ℤ := if h % q i = a i then 1 else 0
      let E := 4 * r i * 2^h - 6 * L i + L i * bit
      let value := ((E.toNat : ℤ) - 4 * r i * 2^h + 6 * L i) / L i
      0 ≤ E ∧ (E.toNat : ℤ) = E ∧ value = bit ∧
        (value = 1 ↔ h % q i = a i) := by
  let r := fun i => max (b i + 1) (2 * L i)
  refine ⟨r, fun i => lt_of_lt_of_le (by omega : b i < b i + 1) (le_max_left _ _), ?_⟩
  intro i h bit E value
  have hl := hL i
  have hr : 2 * L i ≤ r i := le_max_right _ _
  have hg : 4 * r i ≤ 4 * r i * 2^h :=
    le_mul_of_one_le_right (by omega) (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2))
  have hb : 0 ≤ bit := by unfold bit; split <;> decide
  have he : 0 ≤ E := by
    unfold E
    exact add_nonneg (by omega : 0 ≤ 4 * r i * 2^h - 6 * L i) (mul_nonneg hl.le hb)
  have hc : (E.toNat : ℤ) = E := Int.toNat_of_nonneg he
  have hv : value = bit := by
    unfold value
    rw [hc, show E - 4 * r i * 2^h + 6 * L i = L i * bit by unfold E; ring]
    unfold bit
    split
    · rw [mul_one, Int.ediv_self (ne_of_gt hl)]
    · simp
  refine ⟨he, hc, hv, ?_⟩
  rw [hv]
  by_cases hq : h % q i = a i <;> simp [bit, hq]

end Q473.CE74.UniformExponent91
