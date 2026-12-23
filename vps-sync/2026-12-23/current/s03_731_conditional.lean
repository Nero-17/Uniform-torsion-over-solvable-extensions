import Mathlib

namespace Q473Plus.Surface731

variable {α : Type*} (f : ℕ → α)

def PositivePeriod (t : ℕ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → f (h + t) = f h

def ShiftedTailPeriod (t : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (n + t + 1) = f (n + 1)

/-- The peak value singles out multiples of the modular order on positive levels. -/
theorem periods {d : ℕ} (hd : 0 < d) (peak : α)
    (hpeak : ∀ h : ℕ, 1 ≤ h → (f h = peak ↔ d ∣ h))
    (hperiod : PositivePeriod f d) (t : ℕ) :
    (ShiftedTailPeriod f t ↔ d ∣ t) ∧ (PositivePeriod f t ↔ d ∣ t) := by
  have shift : PositivePeriod f t → ShiftedTailPeriod f t := by
    intro ht
    refine ⟨0, fun n _ => ?_⟩
    rw [show n + t + 1 = n + 1 + t by omega]
    exact ht (n + 1) (by omega)
  have force : ShiftedTailPeriod f t → d ∣ t := by
    rintro ⟨N, hN⟩
    let m := d * (N + 1)
    have hm : N + 1 ≤ m := by
      simpa [m] using Nat.mul_le_mul_right (N + 1) (show 1 ≤ d by omega)
    have dm : d ∣ m := ⟨N + 1, rfl⟩
    have eq := hN (m - 1) (by omega)
    rw [show m - 1 + t + 1 = m + t by omega,
        show m - 1 + 1 = m by omega] at eq
    have dm' := (hpeak (m + t) (by omega)).mp
      (eq.trans ((hpeak m (by omega)).mpr dm))
    simpa using Nat.dvd_sub dm' dm
  have extendPeriod : d ∣ t → PositivePeriod f t := by
    clear shift force
    rintro ⟨k, rfl⟩
    intro h hh
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hperiod _ (by omega), ih]
  exact ⟨⟨force, fun h => shift (extendPeriod h)⟩,
    ⟨fun h => force (shift h), extendPeriod⟩⟩

theorem leastPeriods {d : ℕ} (hd : 0 < d) (peak : α)
    (hpeak : ∀ h : ℕ, 1 ≤ h → (f h = peak ↔ d ∣ h))
    (hperiod : PositivePeriod f d) :
    IsLeast {t : ℕ | 0 < t ∧ ShiftedTailPeriod f t} d ∧
    IsLeast {t : ℕ | 0 < t ∧ PositivePeriod f t} d := by
  have hp := periods f hd peak hpeak hperiod
  exact ⟨⟨⟨hd, (hp d).1.mpr (dvd_refl d)⟩,
      fun t ht => Nat.le_of_dvd ht.1 ((hp t).1.mp ht.2)⟩,
    ⟨⟨hd, hperiod⟩, fun t ht => Nat.le_of_dvd ht.1 ((hp t).2.mp ht.2)⟩⟩

end Q473Plus.Surface731
