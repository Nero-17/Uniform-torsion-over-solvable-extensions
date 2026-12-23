import Mathlib

namespace Q473.CE74.CommonPhase111

variable {ι : Type*} (s : Finset ι) (p : ι → ℕ) (f : ι → ℕ → ℚ)

private theorem iterate_shift {g : ℕ → ℚ} {q : ℕ}
    (h : ∀ n, g (n + q) = g n) (n k : ℕ) :
    g (n + k * q) = g n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]

theorem common_period (pos : ∀ i ∈ s, 0 < p i)
    (per : ∀ i ∈ s, ∀ n, f i (n + p i) = f i n) :
    0 < s.lcm p ∧ ∀ i ∈ s, ∀ n, f i (n + s.lcm p) = f i n := by
  refine ⟨Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi => (pos i hi).ne'), ?_⟩
  intro i hi n
  obtain ⟨k, hk⟩ := (Finset.dvd_lcm hi : p i ∣ s.lcm p)
  rw [hk, Nat.mul_comm]
  exact iterate_shift (per i hi) n k

theorem paired_lift (pos : ∀ i ∈ s, 0 < p i)
    (per : ∀ i ∈ s, ∀ n, f i (n + p i) = f i n) (N n d : ℕ) :
    ∃ k : ℕ, N ≤ n + k * s.lcm p ∧ N ≤ n + d + k * s.lcm p ∧
      ∀ i ∈ s, f i (n + k * s.lcm p) = f i n ∧
        f i (n + d + k * s.lcm p) = f i (n + d) := by
  obtain ⟨hp, h⟩ := common_period s p f pos per
  have bound : N ≤ N * s.lcm p := by
    simpa using Nat.mul_le_mul_left N (show 1 ≤ s.lcm p from hp)
  exact ⟨N, bound.trans (Nat.le_add_left _ _), bound.trans (Nat.le_add_left _ _),
    fun i hi => ⟨iterate_shift (h i hi) n N, iterate_shift (h i hi) (n + d) N⟩⟩

noncomputable def weighted (w : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ s, w i * (f i n : ℝ)

theorem global_shift (pos : ∀ i ∈ s, 0 < p i)
    (per : ∀ i ∈ s, ∀ n, f i (n + p i) = f i n)
    (w : ι → ℝ) (N d : ℕ)
    (h : ∀ n ≥ N, weighted s f w (n + d) = weighted s f w n) (n : ℕ) :
    weighted s f w (n + d) = weighted s f w n := by
  obtain ⟨k, hn, _, eq⟩ := paired_lift s p f pos per N n d
  have e := h _ hn
  rw [Nat.add_right_comm n (k * s.lcm p) d] at e
  calc
    _ = weighted s f w (n + d + k * s.lcm p) := by
      unfold weighted
      exact Finset.sum_congr rfl fun i hi => by rw [(eq i hi).2]
    _ = weighted s f w (n + k * s.lcm p) := e
    _ = _ := by
      unfold weighted
      exact Finset.sum_congr rfl fun i hi => by rw [(eq i hi).1]

#print axioms common_period
#print axioms paired_lift
#print axioms global_shift
end Q473.CE74.CommonPhase111
