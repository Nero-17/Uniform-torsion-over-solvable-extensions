import ExactJoinLie19Reutenauer
import Q473Plus.Exact.ScalarInverse

namespace Q473Plus.Exact
open PowerSeries Finset
variable {p : ℕ} [Fact p.Prime]

theorem tower_letter_power {A : Type} [Ring A] [Algebra ℚ_[p] A]
    (x y : A) (a : DynkinLetter) (k n : ℕ) :
    coeff n ((expWordSeries p x y (.letter a) - 1)^k) =
      coeff n ((exp ℚ_[p] - 1)^k) • (a.eval x y)^n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0 <;> simp [coeff_one, hn]
  | succ k ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro ij hij
    have he : ij.1 + ij.2 = n := by simpa using hij
    rw [ih, map_sub, map_sub]
    by_cases hz : ij.2 = 0
    · rw [hz, constant_word]
      simp
    · rw [expWordSeries, coeff_mk, coeff_one, if_neg hz, sub_zero,
        coeff_one, if_neg hz, sub_zero, coeff_exp]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, he]
      simp

theorem tower_letter_inverse {A : Type} [Ring A] [Algebra ℚ_[p] A]
    (x y : A) (a : DynkinLetter) (n : ℕ) :
    logPart p (expWordSeries p x y (.letter a)) n =
      if n = 1 then a.eval x y else 0 := by
  have hs : (∑ k ∈ Icc 1 n, scalarLog p k • logPower (scalarExp p) k n) =
      if n = 1 then (1 : ℚ_[p]) else 0 := by
    refine Eq.trans ?_ (scalar_inverse (p := p) n)
    apply Finset.sum_subset
    · intro k hk
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
    · intro k hk hnot
      have hz : k = 0 := by
        rw [mem_range] at hk
        rw [mem_Icc] at hnot
        omega
      simp [hz, scalarLog]
  unfold logPart
  calc
    _ = (∑ k ∈ Icc 1 n, scalarLog p k • logPower (scalarExp p) k n) •
        (a.eval x y)^n := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro k hk
      have hk0 : k ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hk).1
      rw [tower_letter_power, scalar_power, smul_smul, scalarLog, if_neg hk0, smul_eq_mul]
    _ = _ := by
      rw [hs]
      by_cases hn : n = 1 <;> simp [hn]

theorem tower_graded_of_closed
    (closed : ∀ f g : PowerSeries (TwoLetters p), WordHomogeneous f → WordHomogeneous g →
      LieLogSeries p f → LieLogSeries p g → LieLogSeries p (f*g)) :
    GradedFreeLieReferences p where
  inverse := tower_letter_inverse (p := p) _ _
  closed := closed

#print axioms tower_graded_of_closed
end Q473Plus.Exact
