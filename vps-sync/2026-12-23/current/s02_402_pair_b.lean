import Mathlib

namespace Q473.CE74.R402B
open Filter

/-- Choose a repeated state already on the tail, with a strictly larger depth.
This avoids any monotonicity hypothesis on the intervening depths. -/
theorem repeatHigher {S : Type*} [Finite S] (s : ℕ → S) (d : ℕ → ℤ)
    (hd : Tendsto d atTop atTop) (a : ℕ) :
    ∃ n m, a ≤ n ∧ n < m ∧ s n = s m ∧ d n < d m := by
  classical
  by_contra bad
  have gone : ∀ v : S, ∀ᶠ m in atTop, s m ≠ v := by
    intro v
    by_cases h : ∃ n, a ≤ n ∧ s n = v
    · obtain ⟨n, hn, rfl⟩ := h
      filter_upwards [eventually_gt_atTop n, hd.eventually (eventually_gt_atTop (d n))]
        with m hm hdm
      exact fun e => bad ⟨n,m,hn,hm,e.symm,hdm⟩
    · filter_upwards [eventually_ge_atTop a] with m hm
      exact fun e => h ⟨m,hm,e⟩
  obtain ⟨m, hm⟩ := (Filter.eventually_all.mpr gone).exists
  exact hm (s m) rfl

theorem commonSlope {S : Type*} [Finite S] (s : ℕ → S) (f : S → S)
    (u : S → ℤ) (d : ℕ → ℤ) (hd : Tendsto d atTop atTop)
    (step : ∀ᶠ h in atTop, s (h+1) = f (s h) ∧ d (h+1) = 2 * d h + u (s h)) :
    ∃ (ρ : ℚ) (β : ℕ → ℚ) (n p : ℕ), 0 < ρ ∧ 0 < p ∧
      ∀ h ≥ n, s (h+p) = s h ∧ β (h+p) = β h ∧
        (d h : ℚ) = ρ * 2^h + β h ∧ β (h+1) = 2 * β h + (u (s h) : ℚ) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 step
  obtain ⟨n,m,han,hnm,hsm,hdm⟩ := repeatHigher s d hd a
  let p := m - n
  have hp : 0 < p := Nat.sub_pos_of_lt hnm
  have hnp : n + p = m := Nat.add_sub_of_le hnm.le
  let ρ : ℚ := ((d m : ℚ) - d n) / ((2 : ℚ)^m - 2^n)
  have den : 0 < (2 : ℚ)^m - 2^n :=
    sub_pos.mpr (pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) hnm)
  have pos : 0 < ρ := div_pos (sub_pos.mpr (by exact_mod_cast hdm)) den
  let β : ℕ → ℚ := fun h => (d h : ℚ) - ρ * 2^h
  have recβ : ∀ h ≥ n, β (h+1) = 2 * β h + (u (s h) : ℚ) := by
    intro h hh
    dsimp only [β]
    rw [(ha h (han.trans hh)).2, pow_succ]
    push_cast
    ring
  have per : ∀ h ≥ n, s (h+p) = s h ∧ β (h+p) = β h := by
    intro h hh
    induction h, hh using Nat.le_induction with
    | base =>
      rw [hnp]
      refine ⟨hsm.symm, ?_⟩
      have e : ρ * ((2 : ℚ)^m - 2^n) = (d m : ℚ) - d n :=
        div_mul_cancel₀ _ den.ne'
      dsimp only [β]
      linarith
    | succ k hk ih =>
      have hkp : n ≤ k + p := hk.trans (Nat.le_add_right _ _)
      rw [show k + 1 + p = k + p + 1 by omega,
        (ha (k+p) (han.trans hkp)).1, (ha k (han.trans hk)).1,
        recβ (k+p) hkp, recβ k hk, ih.1, ih.2]
      exact ⟨rfl,rfl⟩
  refine ⟨ρ, β, n, p, pos, hp, ?_⟩
  intro h hh
  exact ⟨(per h hh).1, (per h hh).2, by dsimp only [β]; ring, recβ h hh⟩

end Q473.CE74.R402B
