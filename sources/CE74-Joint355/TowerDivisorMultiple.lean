import TowerDivisorClear
namespace Q473Plus.Cad
theorem tower_uniform_divisor_multiple {I : Type*}
    (A E : I → ℤ) (S : Finset I)
    (support : ∀ i, i ∉ S → E i = 0)
    (positive : ∀ i ∈ S, 0 < E i → 0 < A i)
    (nonneg : ∀ i, 0 ≤ A i) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, E i ≤ (m : ℤ) * A i := by
  classical
  refine ⟨S.sup (fun i => (E i).toNat) + 1, Nat.succ_pos _, ?_⟩
  intro i
  by_cases h : 0 < E i
  · have hi : i ∈ S := by
      by_contra hn
      exact h.ne' (support i hn)
    have ha : 1 ≤ A i := by
      have := positive i hi h
      omega
    have he : (E i).toNat ≤ S.sup (fun j => (E j).toNat) :=
      Finset.le_sup (f := fun j => (E j).toNat) hi
    calc
      E i ≤ ((S.sup (fun j => (E j).toNat) + 1 : ℕ) : ℤ) := by omega
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ha
  · exact (le_of_not_gt h).trans (mul_nonneg (by positivity) (nonneg i))

theorem tower_divisor_unit_section {K I : Type*} [Field K]
    (ord : I → K → ℤ) (A E : I → ℤ)
    (mul_ord : ∀ i x y, x ≠ 0 → y ≠ 0 →
      ord i (x * y) = ord i x + ord i y)
    (dominates : ∀ i, E i ≤ A i) :
    ∃ t : K, t ≠ 0 ∧ ∀ i, E i ≤ ord i t + A i := by
  refine ⟨1, one_ne_zero, fun i => ?_⟩
  have h := mul_ord i 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  have h1 : ord i 1 = 0 := by omega
  simpa only [h1, zero_add] using dominates i
end Q473Plus.Cad
