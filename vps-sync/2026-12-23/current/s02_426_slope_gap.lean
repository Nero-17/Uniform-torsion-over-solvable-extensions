import Mathlib

namespace Q473.Slope426
open Filter

variable (p : ℕ) [hp : Fact p.Prime]

theorem val_term (c : ℚ) (hc : c ≠ 0) (k : ℤ) :
    padicValRat p (c * (p : ℚ)^k) = padicValRat p c + k := by
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have vp : padicValRat p (p : ℚ) = 1 := by
    simp [padicValRat.of_nat, padicValNat.self]
  have natpow (n : ℕ) : padicValRat p ((p : ℚ)^n) = (n : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ, padicValRat.mul (pow_ne_zero n hn) hn, ih, vp, Nat.cast_succ]
  rw [padicValRat.mul hc (zpow_ne_zero _ hn)]
  congr 1
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_coe, zpow_natCast] using natpow n
  | negSucc n =>
    rw [zpow_negSucc, padicValRat.inv, natpow]
    omega

theorem minimum {I : Type*} (S : Finset I) (ne : S.Nonempty)
    (a b c : I → ℚ) (e : I → ℕ → ℤ) (phase : ℕ → Prop)
    (distinct : Set.InjOn a (S : Set I)) (nz : ∀ i ∈ S, c i ≠ 0)
    (affine : ∀ i ∈ S, ∀ᶠ h in atTop, phase h →
      (e i h : ℚ) = a i * 2^h + b i) :
    ∃ i ∈ S, (∀ j ∈ S, j ≠ i → a i < a j) ∧
      ∀ᶠ h in atTop, phase h → ∀ j ∈ S, j ≠ i →
        padicValRat p (c i * (p : ℚ)^e i h) <
        padicValRat p (c j * (p : ℚ)^e j h) := by
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image a ne
  have lt (j) (hj : j ∈ S) (hne : j ≠ i) : a i < a j :=
    lt_of_le_of_ne (hmin j hj) (fun eq => hne (distinct hj hi eq.symm))
  refine ⟨i, hi, lt, ?_⟩
  let v (j : I) := (padicValRat p (c j) : ℚ) + b j
  have grow : Tendsto (fun h : ℕ => (2 : ℚ)^h) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have all : ∀ᶠ h in atTop, ∀ j : S, phase h → j.val ≠ i →
      padicValRat p (c i * (p : ℚ)^e i h) <
      padicValRat p (c j.val * (p : ℚ)^e j.val h) := by
    apply eventually_all.mpr
    intro j
    by_cases hji : j.val = i
    · exact Eventually.of_forall fun _ _ he => (he hji).elim
    have pos := sub_pos.mpr (lt j.val j.property hji)
    filter_upwards [affine i hi, affine j.val j.property,
      grow.eventually (eventually_gt_atTop ((v i - v j.val) / (a j.val - a i)))]
      with h ei ej gap
    intro ph _
    have g := (div_lt_iff₀ pos).mp gap
    dsimp only [v] at g
    rw [val_term p _ (nz i hi), val_term p _ (nz j.val j.property)]
    apply (Int.cast_lt (R := ℚ)).mp
    rw [Int.cast_add, Int.cast_add, ei ph, ej ph]
    linarith
  filter_upwards [all] with h hh
  exact fun ph j hj => hh ⟨j, hj⟩ ph

end Q473.Slope426
