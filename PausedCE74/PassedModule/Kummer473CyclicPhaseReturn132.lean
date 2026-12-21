import Kummer473ClosedCycleReturn114
namespace Q473.Kummer473

theorem cyclicPhaseReturn132 {S : Type} (loop : Equiv.Perm S) (a : S) (e : ℕ)
    (phase : S → ZMod e)
    (step : ∀ n : ℕ, phase (loop ((loop ^ n) a)) = phase ((loop ^ n) a) + 1)
    (inj : Set.InjOn phase (Set.range fun n : ℕ => (loop ^ n) a)) (m : ℕ) :
    (loop ^ m) a = a ↔ e ∣ m := by
  have pos (n : ℕ) : phase ((loop ^ n) a) = phase a + (n : ZMod e) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change phase (loop ((loop ^ n) a)) = _
      rw [step, ih, Nat.cast_succ, add_assoc]
  have eq : phase ((loop ^ m) a) = phase a ↔ e ∣ m := by
    rw [pos, add_eq_left, ZMod.natCast_eq_zero_iff]
  constructor
  · exact fun h => eq.mp (congrArg phase h)
  · intro h
    exact inj ⟨m,rfl⟩ ⟨0,by simp⟩ (eq.mpr h)

end Q473.Kummer473
