import s08_2228_expdiff
import s08_2228_expbound

namespace Q473.CE74
open scoped Matrix.Norms.Elementwise
open Filter

variable {p m : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin m) (Fin m) ℚ_[p]

private theorem ultraSum2228 {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p])
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Padic.nonarchimedean _ _).trans (max_le (h i) ih)

theorem exp_congr2228 (hm : 1 ≤ m) (X Y : M) (n : ℕ) (hn : 2 ≤ n)
    (hx : ‖X‖ ≤ ((p : ℝ)⁻¹)^2) (hy : ‖Y‖ ≤ ((p : ℝ)⁻¹)^2)
    (hd : ‖Y-X‖ ≤ ((p : ℝ)⁻¹)^n) :
    ‖NormedSpace.exp Y - NormedSpace.exp X‖ ≤ ((p : ℝ)⁻¹)^n := by
  let i₀ : Fin m := ⟨0, hm⟩
  letI : Nonempty (Fin m) := ⟨i₀⟩
  have mulB (A B : M) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
    apply (Matrix.norm_le_iff (mul_nonneg (norm_nonneg A) (norm_nonneg B))).mpr
    intro i j
    rw [Matrix.mul_apply]
    apply ultraSum2228 _ _ _ (by positivity)
    intro k
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_apply_le_norm A (i := i) (j := k))
      (Matrix.norm_apply_le_norm B (i := k) (j := j)) (norm_nonneg _) (norm_nonneg _)
  have ultra (A B : M) : ‖A + B‖ ≤ max ‖A‖ ‖B‖ := by
    apply (Matrix.norm_le_iff ((norm_nonneg A).trans (le_max_left ‖A‖ ‖B‖))).mpr
    intro i j
    rw [Matrix.add_apply]
    exact (Padic.nonarchimedean _ _).trans (max_le_max
      (Matrix.norm_apply_le_norm A (i := i) (j := j))
      (Matrix.norm_apply_le_norm B (i := i) (j := j)))
  have oneB : ‖(1 : M)‖ = 1 := by
    apply le_antisymm
    · apply (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro i j
      rw [Matrix.one_apply]
      split <;> simp
    · simpa using Matrix.norm_apply_le_norm (1 : M) (i := i₀) (j := i₀)
  let term (A : M) (k : ℕ) := (k.factorial : ℚ_[p])⁻¹ • A^k
  have hs (A : M) (ha : ‖A‖ ≤ ((p : ℝ)⁻¹)^2) :
      HasSum (term A) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum ℚ_[p]]
    exact (Q473.ExpBound2228.exp_bound A mulB oneB ha).2.hasSum
  obtain ⟨pos,zero⟩ := expdiff2228 mulB ultra Y X n hn hy hx hd
  have each (k : ℕ) : ‖term Y k - term X k‖ ≤ ((p : ℝ)⁻¹)^n := by
    unfold term
    rw [← smul_sub]
    cases k with
    | zero => rw [zero, norm_zero]; positivity
    | succ k => exact pos _ (Nat.succ_pos k)
  have lim := (hs Y hy).sub (hs X hx)
  have cl : IsClosed {Z : M | ‖Z‖ ≤ ((p : ℝ)⁻¹)^n} :=
    isClosed_le continuous_norm continuous_const
  apply cl.mem_of_tendsto lim
  apply Eventually.of_forall
  intro s
  change ‖∑ k ∈ s, (term Y k - term X k)‖ ≤ ((p : ℝ)⁻¹)^n
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, norm_zero]; positivity
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (ultra _ _).trans (max_le (each k) ih)

#print axioms exp_congr2228
end Q473.CE74
