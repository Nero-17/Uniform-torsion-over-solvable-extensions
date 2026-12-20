import Mathlib

namespace Q473.Volume

variable {L : Type*} [AddCommGroup L]

theorem winding_return_iff (H : AddSubgroup L) (v : L) (x : L ⧸ H) (n : ℕ) :
    (fun y : L ⧸ H => y + QuotientAddGroup.mk v)^[n] x = x ↔ n • v ∈ H := by
  have step : (fun y : L ⧸ H => y + QuotientAddGroup.mk v)^[n] x =
      x + (QuotientAddGroup.mk' H) (n • v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, succ_nsmul, map_add, add_assoc]
      rfl
  rw [step, add_eq_left]
  exact QuotientAddGroup.eq_zero_iff _ 

theorem winding_ray_firstReturn (H : AddSubgroup L) [Finite (L ⧸ H)] (v : L) :
    ∃ e : ℕ, IsLeast {n : ℕ | 0 < n ∧ n • v ∈ H} e ∧
      ∀ x : L ⧸ H, ∀ n : ℕ,
        (fun y : L ⧸ H => y + QuotientAddGroup.mk v)^[n] x = x ↔ e ∣ n := by
  let q := QuotientAddGroup.mk' H
  have mem (n : ℕ) : n • v ∈ H ↔ addOrderOf (q v) ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).symm
  refine ⟨addOrderOf (q v), ⟨⟨addOrderOf_pos _, (mem _).mpr (dvd_refl _)⟩, ?_⟩, ?_⟩
  · intro n hn
    exact Nat.le_of_dvd hn.1 ((mem n).mp hn.2)
  · intro x n
    exact (winding_return_iff H v x n).trans (mem n)

end Q473.Volume
