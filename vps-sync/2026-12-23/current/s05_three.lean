import Mathlib

namespace Q473.S05Three

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℤ

private lemma expandPow (D : M) (n : ℕ) :
    ∃ C : M, (1 + D)^n = 1 + n • D + D * D * C := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨C,h⟩ := ih
    refine ⟨n • (1 : M) + C + C * D, ?_⟩
    rw [pow_succ, h, add_smul, one_smul]
    simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
    abel

private lemma vanish (D B : M) (hd : D = (3 : ℕ) • B)
    (n : ℕ) (hn : n = 3 ∨ ¬ 3 ∣ n) (h : (1 + D)^n = 1) : D = 0 := by
  have liftD : ∀ k : ℕ, ∃ E : M, D = (3^k : ℕ) • E := by
    intro k
    induction k with
    | zero => exact ⟨D, by simp⟩
    | succ k ih =>
      obtain ⟨E,he⟩ := ih
      have step : ∀ i j, (3 : ℤ) ∣ E i j := by
        intro i j
        have hk : (3 : ℤ)^k ≠ 0 := by positivity
        rcases hn with rfl | hn
        · have eq : (3 : ℕ) • D + (3 : ℕ) • (D * D) + D * D * D = 0 := by
            apply add_left_cancel (a := (1 : M))
            rw [add_zero]
            refine Eq.trans ?_ h
            simp only [show ∀ X : M, (3 : ℕ) • X = X + X + X from fun X => by rw [show (3 : ℕ) = 2 + 1 from rfl, add_smul, two_smul, one_smul]]
            noncomm_ring
          have h2 : D * D = (3^k : ℕ) • ((3 : ℕ) • (E * B)) := by
            calc
              _ = ((3^k : ℕ) • E) * ((3 : ℕ) • B) := congrArg₂ (· * ·) he hd
              _ = _ := by rw [smul_mul_assoc, mul_smul_comm]
          have h3 : D * D * D = (3^k : ℕ) • ((3 : ℕ) • ((3 : ℕ) • (E * B * B))) := by
            rw [h2, hd, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
          rw [h3, h2, he] at eq
          have t := congrArg (fun X : M => X i j) eq
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply] at t
          simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at t
          have z : E i j + 3 * (E * B) i j + 3 * (E * B * B) i j = 0 := by
            apply mul_left_cancel₀ (show 3 * (3 : ℤ)^k ≠ 0 by positivity)
            linear_combination t
          omega
        · obtain ⟨C,hC⟩ := expandPow D n
          rw [h] at hC
          have eq : n • D + D * D * C = 0 := by
            apply add_left_cancel (a := (1 : M))
            rw [add_zero, ← add_assoc, ← hC]
          have h2 : D * D = (3^k : ℕ) • ((3 : ℕ) • (E * B)) := by
            calc
              _ = ((3^k : ℕ) • E) * ((3 : ℕ) • B) := congrArg₂ (· * ·) he hd
              _ = _ := by rw [smul_mul_assoc, mul_smul_comm]
          rw [h2, he, smul_mul_assoc, smul_mul_assoc] at eq
          have t := congrArg (fun X : M => X i j) eq
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply] at t
          simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at t
          have z : (n : ℤ) * E i j + 3 * (E * B * C) i j = 0 := by
            apply mul_left_cancel₀ hk
            linear_combination t
          have hp : Prime (3 : ℤ) := by norm_num
          exact (hp.dvd_mul.mp (show (3 : ℤ) ∣ (n : ℤ) * E i j from
            ⟨-(E * B * C) i j, by linarith⟩)).resolve_left (by exact_mod_cast hn)
      choose F hf using step
      refine ⟨Matrix.of F, ?_⟩
      ext i j
      rw [he, Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply, hf i j]
      simp only [nsmul_eq_mul, pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  ext i j
  rw [Matrix.zero_apply]
  by_contra hij
  obtain ⟨E,he⟩ := liftD (D i j).natAbs
  have dv : (3 : ℤ) ^ (D i j).natAbs ∣ D i j := by
    refine ⟨E i j, ?_⟩
    have t := congrArg (fun X : M => X i j) he
    simpa using t
  have le : 3 ^ (D i j).natAbs ≤ (D i j).natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hij)
    obtain ⟨x,hx⟩ := dv
    refine ⟨x.natAbs, ?_⟩
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show (3 : ℤ).natAbs = 3 from rfl] using congrArg Int.natAbs hx
  have lt : ∀ m : ℕ, m < 3^m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  exact (lt _).not_ge le

theorem torsion_free (A : M) (hA : ∃ B : M, A = 1 + (3 : ℕ) • B)
    (n : ℕ) (hn : 0 < n) (h : A^n = 1) : A = 1 := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    obtain ⟨B,hB⟩ := hA
    have hd : A - 1 = (3 : ℕ) • B := by rw [hB, add_sub_cancel_left]
    have ha : 1 + (A - 1) = A := by abel
    by_cases hn3 : 3 ∣ n
    · obtain ⟨m,hm⟩ := hn3
      have hc : ∃ C : M, A^3 = 1 + (3 : ℕ) • C := by
        obtain ⟨C,hC⟩ := expandPow (A - 1) 3
        rw [ha] at hC
        refine ⟨(A - 1) + B * (A - 1) * C, ?_⟩
        rw [hC, smul_add, ← smul_mul_assoc, ← smul_mul_assoc, ← hd, add_assoc]
      have h3 := ih m (by omega) (A^3) hc (by omega) (by rw [← pow_mul, ← hm, h])
      exact sub_eq_zero.mp (vanish _ B hd 3 (.inl rfl) (by rw [ha, h3]))
    · exact sub_eq_zero.mp (vanish _ B hd n (.inr hn3) (by rw [ha, h]))

end Q473.S05Three
