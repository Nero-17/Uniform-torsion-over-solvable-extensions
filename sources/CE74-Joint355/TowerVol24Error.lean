import TowerGrowthBound
open Filter Module
namespace Q473Plus.Cad

theorem tower_vol24_error {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (r : ℕ) (d : ℕ → ℕ)
    (R S : ℕ → ℕ → Type)
    [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ n k, AddCommGroup (S n k)] [∀ n k, Module ℂ (S n k)]
    [∀ n k, FiniteDimensional ℂ (S n k)]
    (emb : ∀ n, ∀ᶠ k in atTop, ∃ f : R n k →ₗ[ℂ] S n k, Function.Injective f)
    (q : ℕ → Polynomial ℝ) (deg : ∀ n, (q n).natDegree ≤ r)
    (hilb : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (S n k) : ℝ) = (q n).eval (m k : ℝ)) :
    ∀ n, ∃ c : ℝ, ∀ᶠ k in atTop,
      ((d n * finrank ℂ (R n k) : ℕ) : ℝ) ≤ c * (m k : ℝ)^r := by
  intro n
  obtain ⟨C,h⟩ := tower_hilbert_cost hm (R n) (S n) (emb n) (q n) (deg n) (hilb n)
  refine ⟨(d n : ℝ) * C, ?_⟩
  filter_upwards [h] with k hk
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)

#print axioms tower_vol24_error
end Q473Plus.Cad
