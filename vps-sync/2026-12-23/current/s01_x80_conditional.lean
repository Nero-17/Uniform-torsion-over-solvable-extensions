import Mathlib

namespace Q473Plus.Period80

def EventuallyPeriodic {α : Type*} (f : ℕ → α) (d : ℕ) : Prop :=
  ∃ N, ∀ h ≥ N, f (h + d) = f h

theorem error_periods {α : Type*} [Zero α] [One α] [NeZero (1 : α)]
    {n : ℕ} (hn : 2 ≤ n) (f g : ℕ → α) (c : α)
    (hf : ∀ h, f h = if n ∣ h then 1 else 0)
    (hg : ∀ h, g h = c) :
    (∀ d, EventuallyPeriodic f d ↔ n ∣ d) ∧
    EventuallyPeriodic f n ∧
    (∀ d, 0 < d → EventuallyPeriodic f d → n ≤ d) ∧
    EventuallyPeriodic g 1 := by
  have periods : ∀ d, EventuallyPeriodic f d ↔ n ∣ d := by
    intro d
    constructor
    · rintro ⟨N, hN⟩
      have hle : N ≤ n * N := by
        simpa using Nat.mul_le_mul_right N (show 1 ≤ n by omega)
      have hm : n ∣ n * N := dvd_mul_right n N
      have he := hN (n * N) hle
      rw [hf, hf, if_pos hm] at he
      by_contra hd
      have hnd : ¬ n ∣ n * N + d := by
        intro h
        apply hd
        simpa using Nat.dvd_sub h hm
      rw [if_neg hnd] at he
      exact NeZero.ne (1 : α) he.symm
    · intro hd
      refine ⟨0, fun h _ => ?_⟩
      have hiff : n ∣ h + d ↔ n ∣ h := by
        constructor
        · intro hsum
          simpa using Nat.dvd_sub hsum hd
        · intro hh
          exact Nat.dvd_add hh hd
      simp only [hf, hiff]
  refine ⟨periods, (periods n).2 (dvd_refl n), ?_, ⟨0, ?_⟩⟩
  · exact fun d hd hp => Nat.le_of_dvd hd ((periods d).1 hp)
  · intro h _
    rw [hg, hg]

end Q473Plus.Period80
