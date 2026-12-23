import Mathlib

open scoped Matrix.Norms.Elementwise

namespace Q473.CE74

-- Amplify a putative equality v(n!) = n using m copies and a final
-- multiple of p^(n+1) at (m+1)n. This forces v(((m+1)n)!) > (m+1)n.
private theorem strictFac {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    multiplicity p n.factorial < n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have normFac (k : ℕ) :
      ‖(k.factorial : ℚ_[p])⁻¹‖ = (p : ℝ) ^ multiplicity p k.factorial := by
    rw [norm_inv, Padic.norm_eq_zpow_neg_valuation
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), Padic.valuation_natCast,
      zpow_neg, inv_inv, zpow_natCast]
  have blocks (k : ℕ) : n.factorial ^ k ∣ (k*n).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.succ_mul]
      apply dvd_trans (Nat.mul_dvd_mul ih (dvd_refl n.factorial))
      refine ⟨(k*n+n).choose (k*n), ?_⟩
      have e := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (k*n) n)
      rw [Nat.add_sub_cancel_left] at e
      rw [← e]
      ring
  let m := p^(n+1) - 1
  let N := (m+1)*n
  have he : m+1 = p^(n+1) := Nat.sub_add_cancel (show 1 ≤ p^(n+1) from Nat.pow_pos hp.out.pos)
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos _) hn
  have hd : n.factorial ^ m * p^(n+1) ∣ N.factorial := by
    have hle : m*n ≤ N-1 := by unfold N; rw [Nat.succ_mul]; omega
    have hdiv : p^(n+1) ∣ N := ⟨n, by unfold N; rw [he]⟩
    have t := Nat.mul_dvd_mul ((blocks m).trans (Nat.factorial_dvd_factorial hle)) hdiv
    have e : (N-1).factorial * N = N.factorial := by
      simpa [Nat.sub_add_cancel hN, mul_comm] using (Nat.factorial_succ (N-1)).symm
    rw [e] at t
    exact t
  obtain ⟨c, hc⟩ := hd
  have hc' : (N.factorial : ℚ_[p]) = (n.factorial : ℚ_[p])^m * (p : ℚ_[p])^(n+1) * c := by
    exact_mod_cast hc
  have bound : ‖((n.factorial : ℚ_[p])⁻¹)^m * ((p : ℚ_[p])⁻¹)^(n+1)‖ ≤
      ‖(N.factorial : ℚ_[p])⁻¹‖ := by
    have hcn : (c : ℚ_[p]) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hc'
      exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)) hc'
    have eq : ((n.factorial : ℚ_[p])⁻¹)^m * ((p : ℚ_[p])⁻¹)^(n+1) =
        (N.factorial : ℚ_[p])⁻¹ * c := by
      rw [inv_pow, inv_pow, ← mul_inv, hc', mul_inv _ (c : ℚ_[p]), mul_assoc, inv_mul_cancel₀ hcn, mul_one]
    rw [eq, norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [← PadicInt.coe_natCast]
    exact (c : ℤ_[p]).property
  rw [norm_mul, norm_pow, norm_pow, normFac, norm_inv, Padic.norm_p,
    inv_inv, ← pow_mul, ← pow_add, normFac] at bound
  have h := (pow_le_pow_iff_right₀ hp1).mp bound
  have hle := h.trans (multiplicity_factorial_le p N)
  by_contra! hbad
  have hm := Nat.mul_le_mul_right m hbad
  unfold N at hle
  rw [Nat.succ_mul, mul_comm m n] at hle
  omega

theorem expdiff2228 {p : ℕ} [hp : Fact p.Prime]
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (mulBound : ∀ A B : Matrix ι ι ℚ_[p], ‖A * B‖ ≤ ‖A‖ * ‖B‖)
    (ultra : ∀ A B : Matrix ι ι ℚ_[p], ‖A + B‖ ≤ max ‖A‖ ‖B‖)
    (X Y : Matrix ι ι ℚ_[p]) (n : ℕ) (_hn : 2 ≤ n)
    (hx : ‖X‖ ≤ ((p : ℝ)⁻¹)^2) (hy : ‖Y‖ ≤ ((p : ℝ)⁻¹)^2)
    (hd : ‖X - Y‖ ≤ ((p : ℝ)⁻¹)^n) :
    (∀ i : ℕ, 1 ≤ i →
      ‖(i.factorial : ℚ_[p])⁻¹ • (X^i - Y^i)‖ ≤ ((p : ℝ)⁻¹)^n) ∧
    ((Nat.factorial 0 : ℚ_[p])⁻¹ • (X^0 - Y^0) = 0) := by
  let q := (p : ℝ)⁻¹
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have q0 : 0 ≤ q := by unfold q; positivity
  have q1 : q ≤ 1 := inv_le_one_of_one_le₀ hp1
  have qq : q^2 ≤ q := by nlinarith
  have xp (j : ℕ) : ‖X^(j+1)‖ ≤ q^(j+1) := by
    induction j with
    | zero => simpa using hx.trans qq
    | succ j ih =>
      rw [pow_succ X (j+1), pow_succ q (j+1)]
      exact (mulBound _ _).trans (mul_le_mul ih (hx.trans qq) (norm_nonneg _) (by positivity))
  have diff (j : ℕ) : ‖X^(j+1) - Y^(j+1)‖ ≤ q^j * q^n := by
    induction j with
    | zero => simpa [q] using hd
    | succ j ih =>
      have e : X^(j+1+1) - Y^(j+1+1) =
          X^(j+1) * (X-Y) + (X^(j+1)-Y^(j+1)) * Y := by
        rw [pow_succ X (j+1), pow_succ Y (j+1), mul_sub, sub_mul]
        abel
      rw [e]
      apply (ultra _ _).trans
      apply max_le
      · exact (mulBound _ _).trans (mul_le_mul (xp j) hd (norm_nonneg _) (by positivity))
      · refine (mulBound _ _).trans ?_
        calc
          _ ≤ (q^j * q^n) * q := mul_le_mul ih (hy.trans qq) (norm_nonneg _) (by positivity)
          _ = _ := by rw [pow_succ q j]; ring
  refine ⟨?_, by simp⟩
  rintro (_ | j) hi
  · omega
  have hfac : ((j+1).factorial : ℚ_[p]) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (j+1)
  have hnorm : ‖((j+1).factorial : ℚ_[p])⁻¹‖ ≤ (p : ℝ)^j := by
    rw [norm_inv, Padic.norm_eq_zpow_neg_valuation hfac, Padic.valuation_natCast,
      zpow_neg, inv_inv, zpow_natCast]
    exact pow_le_pow_right₀ hp1 (Nat.le_of_lt_succ
      (strictFac (j+1) (Nat.succ_pos j)))
  rw [norm_smul]
  refine (mul_le_mul hnorm (diff j) (norm_nonneg _) (by positivity)).trans ?_
  unfold q
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0, one_pow, one_mul]

end Q473.CE74

#print axioms Q473.CE74.expdiff2228
