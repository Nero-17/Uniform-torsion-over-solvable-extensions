import Q473Plus.Volume.FixedLoss
import Q473Plus.Volume.HilbertLoss

open Filter Topology Module
namespace Q473Plus.Volume

/-- The two restriction targets of a common-section comparison may have
different Hilbert polynomials and different thresholds. -/
theorem common_hilbert_loss {r : ℕ} {m a b u w : ℕ → ℕ}
    (hm : ∀ k, 0 < m k)
    (compare : ∀ᶠ k in atTop, |(b k : ℝ) - a k| ≤ max (u k : ℝ) (w k : ℝ))
    (p q : Polynomial ℝ) (hp : p.natDegree ≤ r) (hq : q.natDegree ≤ r)
    (hu : ∀ᶠ k in atTop, (u k : ℝ) ≤ p.eval (m k : ℝ))
    (hw : ∀ᶠ k in atTop, (w k : ℝ) ≤ q.eval (m k : ℝ)) :
    ∃ C : ℝ, ∀ᶠ k in atTop, |(b k : ℝ) - a k| ≤ C * (m k : ℝ)^r := by
  refine ⟨max (∑ j ∈ Finset.range (r+1), |p.coeff j|)
    (∑ j ∈ Finset.range (r+1), |q.coeff j|), ?_⟩
  filter_upwards [compare, hu, hw] with k h x y
  have hk : (1 : ℝ) ≤ m k := by exact_mod_cast (show 1 ≤ m k from hm k)
  have hn : 0 ≤ (m k : ℝ)^r := by positivity
  exact h.trans (max_le
    ((x.trans (hilbert_upper_power p hp hk)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn))
    ((y.trans (hilbert_upper_power q hq hk)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)))

/-- The first space is a direct sum of d copies of the reference space.
Every adjacent pair is compared on common sections. The resulting
estimate has the shape needed for either error in stage_limits_of_rank_errors. -/
theorem relative_rank_loss {r d : ℕ} {m : ℕ → ℕ} (hm : ∀ k, 0 < m k)
    (N : ℕ) (rank u w : ℕ → ℕ → ℕ) (reference upstairs : ℕ → ℕ)
    (first : ∀ k, rank 0 k = d * reference k)
    (last : ∀ k, rank N k = upstairs k)
    (compare : ∀ j < N, ∀ᶠ k in atTop,
      |(rank (j+1) k : ℝ) - rank j k| ≤ max (u j k : ℝ) (w j k : ℝ))
    (hilbert : ∀ j < N, ∃ p q : Polynomial ℝ, p.natDegree ≤ r ∧ q.natDegree ≤ r ∧
      (∀ᶠ k in atTop, (u j k : ℝ) ≤ p.eval (m k : ℝ)) ∧
      (∀ᶠ k in atTop, (w j k : ℝ) ≤ q.eval (m k : ℝ))) :
    ∃ C : ℝ, ∀ᶠ k in atTop,
      |(upstairs k : ℝ) - d * (reference k : ℝ)| ≤ C * (m k : ℝ)^r := by
  have step : ∀ j < N, ∃ C : ℝ, ∀ᶠ k in atTop,
      |(rank (j+1) k : ℝ) - rank j k| ≤ C * (m k : ℝ)^r := by
    intro j hj
    obtain ⟨p,q,hp,hq,hu,hw⟩ := hilbert j hj
    exact common_hilbert_loss (r := r) (a := rank j) (b := rank (j+1))
      (u := u j) (w := w j) hm (compare j hj) p q hp hq hu hw
  obtain ⟨C, hC⟩ := fixed_loss_sum (m := m) (r := r) N rank step
  refine ⟨C, ?_⟩
  filter_upwards [hC] with k h
  rw [last k, first k, Nat.cast_mul] at h
  exact h

end Q473Plus.Volume

