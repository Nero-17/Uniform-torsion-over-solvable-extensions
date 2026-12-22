import Mathlib

namespace Q473Plus.Lie.Greenberg

theorem det_dvd_lower {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    (p : R) (hp : Prime p) (D : R) {n : ℕ} (h : ¬ p ^ n ∣ D) :
    D ∣ p ^ (n - 1) := by
  cases n with
  | zero => exact (h (by simp)).elim
  | succ n =>
    change D ∣ p ^ n
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond D (p ^ n)
    · exact ⟨c, hc.symm⟩
    obtain ⟨d, hd | hd⟩ := PreValuationRing.cond D (p ^ (n + 1))
    · have hcd : c * d = p := by
        apply mul_left_cancel₀ (pow_ne_zero n hp.ne_zero)
        rw [← mul_assoc, hc, hd, pow_succ]
      rcases hp.dvd_or_dvd (show p ∣ c * d by rw [hcd]) with hpc | hpd
      · obtain ⟨a, ha⟩ := hpc
        apply (h ?_).elim
        exact ⟨a, by rw [← hc, ha, pow_succ, mul_assoc]⟩
      · obtain ⟨a, ha⟩ := hpd
        refine ⟨a, ?_⟩
        apply mul_right_cancel₀ hp.ne_zero
        rw [← pow_succ, ← hd, ha, mul_assoc, mul_comm a p]
    · exact (h ⟨d, hd.symm⟩).elim

end Q473Plus.Lie.Greenberg
