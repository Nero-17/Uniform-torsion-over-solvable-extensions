import Mathlib

namespace Q473.CE74

theorem coset_translation_cycle {L : Type*} [AddCommGroup L]
    (H : AddSubgroup L) (v : L) (e : ℕ) (he : 0 < e) (ev : e • v ∈ H)
    (first : ∀ n : ℕ, 0 < n → n • v ∈ H → e ≤ n) (x : L ⧸ H) :
    let T := fun y : L ⧸ H => QuotientAddGroup.mk' H v + y
    (∀ n : ℕ, T^[n] x = x ↔ e ∣ n) ∧ Function.minimalPeriod T x = e := by
  intro T
  let q := QuotientAddGroup.mk' H
  have iter (n : ℕ) : T^[n] x = n • q v + x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, succ_nsmul]
      change q v + (n • q v + x) = n • q v + q v + x
      ac_rfl
  have ret (n : ℕ) : T^[n] x = x ↔ n • v ∈ H := by
    rw [iter, add_eq_right, ← map_nsmul]
    exact QuotientAddGroup.eq_zero_iff _
  have hp : Function.IsPeriodicPt T e x := (ret e).mpr ev
  have period : Function.minimalPeriod T x = e :=
    le_antisymm (hp.minimalPeriod_le he)
      (first _ (hp.minimalPeriod_pos he) ((ret _).mp (Function.isPeriodicPt_minimalPeriod T x)))
  refine ⟨fun n => ?_, period⟩
  rw [← period]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

end Q473.CE74
#print axioms Q473.CE74.coset_translation_cycle
