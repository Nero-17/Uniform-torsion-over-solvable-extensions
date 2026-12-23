import Mathlib

-- K may already be the extension field. T is the tensor action.
theorem rankOneExclusion17671
    {K A B ι : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    [Fintype ι] (tr : A →ₗ[K] K) (τ : B →ₗ[K] K)
    (T : A → A → B)
    (tm : ∀ a b c d, T a b * T c d = T (a * c) (b * d))
    (tt : ∀ a b, τ (T a b) = tr a * tr b)
    (p : A) (hp : p * p = p) (ht : tr p = 1)
    (rank : ∀ b, ∃ k : K, T p p * b * T p p = k • T p p)
    (e d : ι → A) (dual : ∀ a, ∑ i, tr (a * e i) • d i = a)
    (S : B) (hs : S = ∑ i, T (e i) (d i))
    (hl : T p 1 * S = S * T 1 p) (hr : T 1 p * S = S * T p 1)
    (s : Finset ℕ) (c : ℕ → K)
    (hz : ∑ n ∈ s, c n • S ^ n = 0) (hne : ∑ n ∈ s, c n ≠ 0) : False := by
  let P := T p p
  have hid : P * P = P := by simp only [P, tm, hp]
  have htP : τ P = 1 := by simp [P, tt, ht]
  have hcomm : P * S = S * P := by
    have hfac : P = T p 1 * T 1 p := by simp [P, tm]
    calc
      P * S = T p 1 * (T 1 p * S) := by rw [hfac, mul_assoc]
      _ = S * (T 1 p * T p 1) := by rw [hr, ← mul_assoc, hl, mul_assoc]
      _ = S * P := by simp [P, tm]
  have htrace : τ (P * S) = 1 := by
    have h := congrArg (fun x : A => tr (p * x)) (dual p)
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, hp, ht] at h
    rw [hs, Finset.mul_sum, map_sum]
    simp only [P, tm, tt]
    exact h
  obtain ⟨k, hk⟩ := rank S
  change P * S * P = k • P at hk
  rw [hcomm, mul_assoc, hid] at hk
  have hk1 : k = 1 := by
    rw [hcomm, hk, map_smul, htP, smul_eq_mul, mul_one] at htrace
    exact htrace
  rw [hk1, one_smul] at hk
  have hpow (n : ℕ) : S ^ n * P = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hk, ih]
  have h := congrArg (fun x : B => τ (x * P)) hz
  simp only [Finset.sum_mul, smul_mul_assoc, hpow, map_sum, map_smul, htP,
    smul_eq_mul, mul_one, zero_mul, map_zero] at h
  exact hne h
