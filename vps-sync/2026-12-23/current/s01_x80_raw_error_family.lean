import s01_x80_pulse_block
import s01_x80_log_normalize
import s01_x80_conditional

namespace Q473.X80
open Q473.CE74.Pulse80 Q473Plus.Period80

private theorem shift_period (f : ℕ → ℝ) (c : ℝ) (d : ℕ) :
    EventuallyPeriodic f d ↔ EventuallyPeriodic (fun h => f h + c) d := by
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨N, fun h hh => congrArg (fun x => x + c) (hN h hh)⟩
  · rintro ⟨N,hN⟩
    exact ⟨N, fun h hh => add_right_cancel (hN h hh)⟩

theorem raw_error_family (p : ℕ) (hp : p.Prime) (B : ℕ) (T : ℕ → ℕ) :
    ∃ (q : ℕ) (w : ℕ → ℕ) (u n r : ℕ),
      B < q ∧ 2 ≤ q ∧ w = pulse q ∧
      (∀ h, w h = 0 ∨ w h = 1) ∧ w 0 = 1 ∧ w 1 = 0 ∧
      (∀ h, w (h + q) = w h) ∧
      (∑ h ∈ Finset.range q, w h * 2 ^ (q - 1 - h)) = u ∧
      u = 2 ^ (q - 1) ∧ n = 2 ^ q - 1 ∧ 3 ≤ n ∧
      Nat.Coprime u n ∧ 0 < u ∧ u < n ∧
      max (T n) (30*n) ≤ r ∧ Nat.ModEq n r u ∧
      let m := fun h : ℕ => 2 * r * 2 ^ h
      let c := 2 * n - 2
      let f := fun h => Real.logb (p : ℝ) ((p ^ (m h - c + w h) : ℕ) : ℝ) - m h
      let g := fun h => Real.logb (p : ℝ) ((p ^ m h : ℕ) : ℝ) - m h
      (∀ h, c ≤ m h ∧ f h + c = w h) ∧
      (∀ d, EventuallyPeriodic f d ↔ q ∣ d) ∧
      EventuallyPeriodic f q ∧
      (∀ d, 0 < d → EventuallyPeriodic f d → q ≤ d) ∧
      (∀ h, g h = 0) ∧ EventuallyPeriodic g 1 := by
  obtain ⟨q,w,u,n,r,hB,hq,hw,bits,h0,h1,per,block,hu,hn,cop,pos,lt,hr,modr⟩ :=
    pulse_block B (fun t => max (T t) (30*t))
  have hu' : 1 < u := by
    rw [hu]
    exact one_lt_pow₀ (by decide : (1 : ℕ) < 2) (by omega)
  have hn' : 3 ≤ n := by omega
  have norm := log_normalize p r n hp (le_trans (le_max_right _ _) hr) hn' w bits
  refine ⟨q,w,u,n,r,hB,hq,hw,bits,h0,h1,per,block,hu,hn,hn',cop,pos,lt,
    le_trans (le_max_left _ _) hr,modr,?_⟩
  let m := fun h : ℕ => 2 * r * 2 ^ h
  let c := 2 * n - 2
  let f := fun h => Real.logb (p : ℝ) ((p ^ (m h - c + w h) : ℕ) : ℝ) - m h
  let g := fun h => Real.logb (p : ℝ) ((p ^ m h : ℕ) : ℝ) - m h
  have hf : ∀ h, f h + (c : ℝ) = if q ∣ h then 1 else 0 := by
    intro h
    have e : f h + (c : ℝ) = (w h : ℝ) := (norm h).2.1
    rw [e, hw]
    by_cases hqdiv : q ∣ h <;> simp [pulse, hqdiv]
  have hg : ∀ h, g h = 0 := fun h => (norm h).2.2
  obtain ⟨all, least, lower, constant⟩ :=
    error_periods hq (fun h => f h + (c : ℝ)) g 0 hf hg
  exact ⟨fun h => ⟨(norm h).1,(norm h).2.1⟩,
    fun d => (shift_period f c d).trans (all d),
    (shift_period f c q).mpr least,
    fun d hd h => lower d hd ((shift_period f c d).mp h), hg, constant⟩

end Q473.X80
