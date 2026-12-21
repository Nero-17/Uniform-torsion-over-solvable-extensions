import TraceMarked04

namespace Q473Plus.Lie.Primes
open Matrix

/-- CE74 1723–1732. Block sizes come from the simple factors, independently
of the rank-one test. The dimension bound uses all marked summands. -/
theorem trace_dimension_bounds05 {n : ℕ} (g : ℕ)
    (copies degree homology : Fin n → ℕ)
    (positive : ∀ i, 0 < copies i ∧ 0 < degree i ∧ 0 < homology i)
    (nonCM : ∀ i, homology i = 1 → degree i ≠ 1)
    (dimension : ∑ i, copies i * degree i * (homology i * degree i) = 2*g) :
    ∀ i, 2 ≤ homology i * degree i ∧ homology i * degree i ≤ 2*g := by
  intro i
  obtain ⟨hc, hd, ht⟩ := positive i
  constructor
  · have h₁ := Nat.le_mul_of_pos_right (homology i) hd
    have h₂ := Nat.le_mul_of_pos_left (degree i) ht
    have h := nonCM i
    omega
  · calc
      _ ≤ copies i * degree i * (homology i * degree i) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos hc hd)
      _ ≤ ∑ j, copies j * degree j * (homology j * degree j) :=
        Finset.single_le_sum (f := fun j => copies j * degree j * (homology j * degree j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = 2*g := dimension

end Q473Plus.Lie.Primes
