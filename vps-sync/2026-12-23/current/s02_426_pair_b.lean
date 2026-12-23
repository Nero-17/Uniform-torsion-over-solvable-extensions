import Mathlib

namespace Q473.CE74.R426B

open Finset

def recovered (s : ℕ → ℚ) (i : ℕ) : ℚ :=
  (∑ j ∈ range (i + 1), s j) - ∑ j ∈ range i, s j

theorem recover (s : ℕ → ℚ) : recovered s = s := by
  funext i
  simp [recovered, sum_range_succ]

theorem smith_slopes (n N p : ℕ) (s : ℕ → ℚ)
    (d a r : ℕ → ℕ → ℚ)
    (smith : ∀ h ≥ N, ∀ k ≤ n, d k h = ∑ j ∈ range k, a j h)
    (phase : ∀ h ≥ N, ∀ k ≤ n,
      d k h = (∑ j ∈ range k, s j) * 2 ^ h + r k (h % p)) :
    ∃ b : ℕ → ℕ → ℚ,
      (∀ i h, b i (h + p) = b i h) ∧
      (∀ h ≥ N, ∀ i < n, a i h = recovered s i * 2 ^ h + b i h) ∧
      (∀ i < n, recovered s i = s i) ∧
      ((range n).filter (fun i => recovered s i = 0)).card =
        ((range n).filter (fun i => s i = 0)).card ∧
      (∀ h ≥ N, ∀ i < n, s i = 0 → a i (h + p) = a i h) := by
  let b : ℕ → ℕ → ℚ := fun i h => r (i + 1) (h % p) - r i (h % p)
  have per (i h : ℕ) : b i (h + p) = b i h := by
    simp [b, Nat.add_mod_right]
  have form (h : ℕ) (hh : h ≥ N) (i : ℕ) (hi : i < n) :
      a i h = recovered s i * 2 ^ h + b i h := by
    have diff : a i h = d (i + 1) h - d i h := by
      rw [smith h hh _ hi, smith h hh _ hi.le, sum_range_succ]
      ring
    rw [diff, phase h hh _ hi, phase h hh _ hi.le]
    unfold recovered b
    ring
  refine ⟨b, per, form, ?_, ?_, ?_⟩
  · intro i _
    rw [recover]
  · rw [recover]
  · intro h hh i hi hz
    rw [form (h + p) (by omega) i hi, form h hh i hi, per, recover, hz, zero_mul, zero_mul]

end Q473.CE74.R426B
