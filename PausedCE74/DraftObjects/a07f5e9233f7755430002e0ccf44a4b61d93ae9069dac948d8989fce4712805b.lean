import D11
namespace Q473Plus.Lie.Nearby
open Matrix

/-- Use the same grid point for every action operator and the degree estimate. -/
theorem audit10_grid_reverse {n m g : ℕ}
    (T : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (u : Fin m → Fin (n+1))
    (hne : (∑ j, ((u j).val : ℤ) • T j).det ≠ 0) :
    let M := ∑ j, ((u j).val : ℤ) • T j
    let D := max 1 (Finset.univ.sup fun v : Fin m → Fin (n+1) =>
      (∑ j, ((v j).val : ℤ) • T j).det.natAbs)
    ∃ N : Matrix (Fin n) (Fin n) ℤ,
      N * M = (M.det.natAbs : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      M * N = (M.det.natAbs : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      (∀ A B : Matrix (Fin n) (Fin n) ℤ,
        (∀ j, T j * A = B * T j) → N * B = A * N) ∧
      M.det.natAbs ^ (2*g) ≤ D ^ (2*g) := by
  intro M D
  obtain ⟨N, hl, hr⟩ := d11_reverse M
  refine ⟨N, hl, hr, ?_, ?_⟩
  · intro A B h
    have ha : (M.det.natAbs : ℤ) ≠ 0 := by
      rw [Int.natCast_natAbs]
      exact abs_ne_zero.mpr hne
    apply d11_intertwine ha hl hr
    unfold M
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc, mul_smul_comm, h j]
  · apply Nat.pow_le_pow_left
    exact le_trans (Finset.le_sup (f := fun v : Fin m → Fin (n+1) =>
      (∑ j, ((v j).val : ℤ) • T j).det.natAbs) (Finset.mem_univ u)) (le_max_right _ _)

end Q473Plus.Lie.Nearby
