import Mathlib

namespace Q473.Depth507

-- v is the valuation of a nonzero entry. Zero entries are unchanged
-- by division and already lie in every power of p.
def Deep (n t : ℤ) : Prop :=
  (∀ i j v : ℤ, 2*t ≤ n*v+j-i → t ≤ n*(v-12)+j-i) ∧
  (∀ i j v : ℤ, 1 ≤ i → j ≤ n → t ≤ n*v+j-i → 2 ≤ v)

theorem deep (n t : ℤ) (hn : 3 ≤ n) (ht : 30*n ≤ t) : Deep n t := by
  constructor
  · intro i j v hv
    nlinarith
  · intro i j v hi hj hv
    by_contra h
    have hv' : v ≤ 1 := by omega
    have := mul_le_mul_of_nonneg_left hv' (show 0 ≤ n by omega)
    nlinarith

theorem layers (n r : ℤ) (hn : 3 ≤ n) (hr : 30*n ≤ r) (h : ℕ) :
    30*n ≤ r*2^h ∧ Deep n (r*2^h) := by
  have ht : 30*n ≤ r*2^h := by
    induction h with
    | zero => simpa using hr
    | succ h ih =>
      rw [pow_succ, ← mul_assoc]
      omega
  exact ⟨ht, deep n _ hn ht⟩

theorem iterate_commutator {L G : Type*} (S : ℤ → L) (bracket : L → L)
    (exp : L → G) (derived : G → G)
    (n r : ℤ) (hn : 3 ≤ n) (hr : 30*n ≤ r)
    (br : ∀ h : ℕ, bracket (S (r*2^h)) = S (2*(r*2^h)))
    (logs : ∀ t : ℤ, Deep n t → bracket (S t) = S (2*t) →
      derived (exp (S t)) = exp (bracket (S t))) (h : ℕ) :
    derived^[h] (exp (S r)) = exp (S (r*2^h)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', ih, logs _ (layers n r hn hr h).2 (br h),
      br h, pow_succ]
    ring_nf

end Q473.Depth507
