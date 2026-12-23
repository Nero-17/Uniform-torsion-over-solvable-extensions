import Mathlib

open Filter Topology

namespace Q473.CE74

theorem inverse_tail_528 {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    (Q : ℕ → AddSubgroup R) (closed : ∀ i, IsClosed (Q i : Set R))
    (dec : Antitone Q)
    (prod : ∀ i j, ∀ a ∈ Q i, ∀ b ∈ Q j, a * b ∈ Q (i + j))
    (u : Rˣ) (t : ℕ) (x : R) (defx : x = (u : R) - 1)
    (hx : x ∈ Q t) (lim : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0)) :
    (↑(u⁻¹) : R) - 1 ∈ Q t ∧ (↑(u⁻¹) : R) - 1 + x ∈ Q (2 * t) := by
  let y : R := ↑(u⁻¹) - 1
  have step : -x - x * y = y := by
    unfold y
    rw [defx, sub_mul, mul_sub, Units.mul_inv, mul_one, one_mul]
    abel
  have stable (z : R) (hz : z ∈ Q t) : -x - x * z ∈ Q t :=
    (Q t).sub_mem ((Q t).neg_mem hx)
      (dec (Nat.le_add_right t t) (prod t t x hx z hz))
  have approx (n : ℕ) : y - x ^ (n + n) * y ∈ Q t := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : -x - x * (-x - x * (y - x ^ (n + n) * y)) =
          y - x ^ (n.succ + n.succ) * y := by
        have shift (z : R) : -x - x * (y - z) = y + x * z := by
          calc
            _ = (-x - x * y) + x * z := by rw [mul_sub]; abel
            _ = _ := by rw [step]
        rw [shift, mul_add, ← sub_sub, step]
        rw [show n.succ + n.succ = 2 + (n + n) by omega,
          pow_add x 2 (n + n), pow_two x, mul_assoc (x * x), mul_assoc x x]
      rw [← he]
      exact stable _ (stable _ ih)
  have sub : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have conv : Tendsto (fun n : ℕ => y - x ^ (n + n) * y) atTop (𝓝 (y - 0 * y)) :=
    tendsto_const_nhds.sub ((lim.comp sub).mul tendsto_const_nhds)
  rw [zero_mul, sub_zero] at conv
  have hy : y ∈ Q t := (closed t).mem_of_tendsto conv (Eventually.of_forall approx)
  refine ⟨hy, ?_⟩
  change y + x ∈ Q (2 * t)
  rw [show y + x = -(x * y) by nth_rw 1 [← step]; abel, two_mul]
  exact (Q (t + t)).neg_mem (prod t t x hx y hy)

end Q473.CE74
