import SearchZero
namespace Q473Plus.Effect.FiniteProof
open Payload Atlas Polynomial
namespace ZeroCode
def deg (f : Row) (N : ℕ) : ℕ :=
  ((Finset.range (N+1)).filter (fun j => f j ≠ 0)).sup id

theorem deg_spec (f : Polynomial ℚ) (N : ℕ) (le : f.natDegree ≤ N) (ne : f ≠ 0) :
    deg f.coeff N = f.natDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact le_of_not_gt fun h => (Finset.mem_filter.mp hi).2 (coeff_eq_zero_of_natDegree_lt h)
  · apply Finset.le_sup (f := id)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le),by
      change f.coeff f.natDegree ≠ 0
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ne⟩

def step (f a : Row) (d s : ℕ) : Row :=
  fun n => a n - a (d+s) * (if s ≤ n then f (n-s) else 0)

theorem step_spec (f a : Polynomial ℚ) (d s : ℕ) :
    step f.coeff a.coeff d s = (a - C (a.coeff (d+s)) * (f * X^s)).coeff := by
  funext n
  rw [coeff_sub,coeff_C_mul]
  by_cases h : s ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [step,if_pos (Nat.le_add_right s m),Nat.add_sub_cancel_left]
    rw [Nat.add_comm s m,coeff_mul_X_pow]
  · rw [step,if_neg h,coeff_mul_X_pow']
    simp [h]

def reduce (f : Row) (d : ℕ) : ℕ → Row → Bool
  | 0, a => (List.range d).all (fun i => decide (a i = 0))
  | s+1, a => reduce f d s (step f a d s)

theorem reduce_spec (f : Polynomial ℚ) (mon : f.Monic) (s : ℕ) (a : Polynomial ℚ)
    (small : ∀ n, f.natDegree + s ≤ n → a.coeff n = 0) :
    reduce f.coeff f.natDegree s a.coeff = true ↔ f ∣ a := by
  induction s generalizing a with
  | zero =>
    rw [reduce,List.all_eq_true]
    constructor
    · intro h
      have ha : a = 0 := by
        ext n
        rw [coeff_zero]
        by_cases hn : n < f.natDegree
        · exact of_decide_eq_true (h n (List.mem_range.mpr hn))
        · exact small n (by omega)
      rw [ha]
      exact dvd_zero f
    · intro h n _
      by_cases ha : a = 0
      · simp [ha]
      have le := natDegree_le_of_dvd h ha
      have hx := small a.natDegree (by omega)
      rw [coeff_natDegree] at hx
      exact False.elim ((leadingCoeff_ne_zero.mpr ha) hx)
  | succ s ih =>
    rw [reduce,step_spec,ih]
    · exact (dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_right f (X^s)) _))
    · intro n hn
      rw [← step_spec,step,if_pos (show s ≤ n by omega)]
      by_cases he : n = f.natDegree + s
      · subst n
        rw [Nat.add_sub_cancel,coeff_natDegree,mon.leadingCoeff,mul_one,sub_self]
      · rw [small n (by omega),coeff_eq_zero_of_natDegree_lt (show f.natDegree < n-s by omega),
          mul_zero,sub_self]
end ZeroCode
end Q473Plus.Effect.FiniteProof
