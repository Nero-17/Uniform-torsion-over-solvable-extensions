import TowerVol24Lead

open Filter
namespace Q473Plus.Cad

/-- Choose the actual Hilbert polynomial from the Euler expansion.
The support estimate concerns the base polynomial alone. The error
has degree strictly below r, including the case r = 0. -/
theorem tower_vol24_euler {C : Type} (s : Finset C) (e deg : C → ℕ)
    (r : ℕ) (q remainder : Polynomial ℝ) (length : ℕ) (weight : ℝ)
    (m sections : ℕ → ℕ) (chi : ℕ → ℝ)
    (support : q.natDegree ≤ r)
    (lower : remainder.degree < (r : WithBot ℕ))
    (expansion : ∀ t : ℕ, chi t =
      (length : ℝ) * q.eval (t : ℝ) + remainder.eval (t : ℝ))
    (serre : ∀ᶠ k in atTop, (sections k : ℝ) = chi (m k))
    (mass : length = ∑ x ∈ s, e x * deg x)
    (normal : ((r+1).factorial : ℝ) * q.coeff r = weight) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧
      (∀ᶠ k in atTop, (sections k : ℝ) = p.eval (m k : ℝ)) ∧
      ((r+1).factorial : ℝ) * p.coeff r =
        weight * ((∑ x ∈ s, e x * deg x : ℕ) : ℝ) := by
  refine ⟨Polynomial.C (length : ℝ) * q + remainder, ?_, ?_, ?_⟩
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      simpa only [Polynomial.natDegree_C, zero_add] using support
    · exact Polynomial.natDegree_le_of_degree_le lower.le
  · filter_upwards [serre] with k hk
    rw [hk, expansion, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  · refine tower_vol24_lead s e deg r _ q length weight ?_ mass normal
    rwa [add_sub_cancel_left]

#print axioms tower_vol24_euler
end Q473Plus.Cad
