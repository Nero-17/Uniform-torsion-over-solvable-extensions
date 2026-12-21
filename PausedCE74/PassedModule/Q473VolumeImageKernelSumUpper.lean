import Q473VolumeGermUpper
import Q473VolumeImageTransition

open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volumeImageKernelSumUpper
    (r d e : ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ)
    (A H : ℕ → Type) [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    (W Z : ℕ → ℕ → Type)
    [∀ j k, AddCommGroup (W j k)] [∀ j k, Module ℂ (W j k)]
    [∀ j k, AddCommGroup (Z j k)] [∀ j k, Module ℂ (Z j k)]
    [∀ j k, FiniteDimensional ℂ (Z j k)]
    (ρ : ∀ j k, A k →ₗ[ℂ] W j k)
    (nest : ∀ j k, LinearMap.ker (ρ (j+1) k) ≤ LinearMap.ker (ρ j k))
    (zero : ∀ᶠ k in atTop, ρ 0 k = 0)
    (base : ∀ᶠ k in atTop, (finrank ℂ (H k) : ℝ) = q.eval (m k : ℝ))
    (principal : ∀ j k,
      LinearMap.ker (volumeImageTransition (ρ j k) (ρ (j+1) k) (nest j k))
        →ₗ[ℂ] (Fin d → H k))
    (support : ∀ j k, LinearMap.ker (principal j k) →ₗ[ℂ] Z j k)
    (err : ℕ → Polynomial ℝ)
    (low : ∀ j < e, (err j).degree < (r : WithBot ℕ))
    (bound : ∀ j < e, ∀ᶠ k in atTop, Function.Injective (support j k) ∧
      (finrank ℂ (Z j k) : ℝ) ≤ (err j).eval (m k : ℝ)) :
    (∑ j ∈ Finset.range e, err j).degree < (r : WithBot ℕ) ∧
    ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (ρ e k)) : ℝ) ≤
      (e : ℝ) * d * q.eval (m k : ℝ) + (∑ j ∈ Finset.range e, err j).eval (m k : ℝ) := by
  induction e with
  | zero =>
    constructor
    · simp
    · filter_upwards [zero] with k hk
      rw [hk]
      simp
  | succ e ih =>
    obtain ⟨hd, hu⟩ := ih (fun j hj => low j (Nat.lt_succ_of_lt hj))
      (fun j hj => bound j (Nat.lt_succ_of_lt hj))
    rw [Finset.sum_range_succ]
    refine ⟨lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt hd (low e (Nat.lt_succ_self e))), ?_⟩
    filter_upwards [hu, base, bound e (Nat.lt_succ_self e)] with k hk hb hs
    have step := volumeGermUpperOfKernel _
      (volumeImageTransition_onto (ρ e k) (ρ (e+1) k) (nest e k))
      d (principal e k) (support e k) hs.1
    rw [hb] at step
    rw [Polynomial.eval_add, Nat.cast_succ]
    linarith only [hk, step, hs.2]

end Q473Plus.Cad
