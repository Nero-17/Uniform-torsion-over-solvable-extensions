import TowerModels

open Filter Module
namespace Q473Plus.Cad

theorem tower_hilbert_cost {d : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (V U : ℕ → Type*) [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)]
    [∀ k, FiniteDimensional ℂ (U k)]
    (embed : ∀ᶠ k in atTop, ∃ f : V k →ₗ[ℂ] U k, Function.Injective f)
    (p : Polynomial ℝ) (deg : p.natDegree ≤ d)
    (hilb : ∀ᶠ k in atTop, (finrank ℂ (U k) : ℝ) = p.eval (m k : ℝ)) :
    ∃ C : ℝ, ∀ᶠ k in atTop, (finrank ℂ (V k) : ℝ) ≤ C * (m k : ℝ)^d := by
  refine ⟨∑ i ∈ Finset.range (d + 1), |p.coeff i|, ?_⟩
  filter_upwards [embed, hilb, hm.eventually (eventually_ge_atTop 1)] with k he hk hmk
  obtain ⟨f, hf⟩ := he
  have h : (finrank ℂ (V k) : ℝ) ≤ finrank ℂ (U k) := by
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective hf
  refine h.trans ?_
  rw [hk, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le deg), Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (by exact_mod_cast hmk) hi')
    (by positivity) (abs_nonneg _)

theorem tower_hilbert_bound {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (V U : ℕ → Type*) [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)]
    [∀ k, FiniteDimensional ℂ (U k)]
    (embed : ∀ᶠ k in atTop, ∃ f : V k →ₗ[ℂ] U k, Function.Injective f)
    (p : Polynomial ℝ) (deg : p.natDegree ≤ r + 1)
    (hilb : ∀ᶠ k in atTop, (finrank ℂ (U k) : ℝ) = p.eval (m k : ℝ)) :
    ∃ M : ℝ, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (V k) ≤ M := by
  obtain ⟨C, hc⟩ := tower_hilbert_cost hm V U embed p deg hilb
  refine ⟨((r+1).factorial : ℝ) * C, ?_⟩
  filter_upwards [hc, hm.eventually (eventually_gt_atTop 0)] with k hk hmk
  refine (mul_le_mul_of_nonneg_left hk (show 0 ≤ ((r+1).factorial : ℝ) /
    (m k : ℝ)^(r+1) by positivity)).trans ?_
  have hn : (m k : ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp)

end Q473Plus.Cad
