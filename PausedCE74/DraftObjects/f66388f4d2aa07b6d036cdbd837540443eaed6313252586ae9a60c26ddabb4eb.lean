import Mathlib

namespace Q473Plus.Cad
open scoped Classical

/-- One finite family of nontrivial powers works for all layers of a short ray. -/
theorem volume_short_ray_power_family {A : Type*} [Group A] (t : A)
    (w : ℝ) (hw : 0 < w) :
    ∃ powers : Finset ℕ, (∀ k ∈ powers, 0 < k ∧ t ^ k ≠ 1) ∧
      ∀ e : ℕ, 0 < e →
        (if orderOf t = 0 then w * e < 1 else e < orderOf t) →
        ∀ (D : Type) (σ : Equiv.Perm D) (x : D), (σ ^ e) x = x →
          ∃ k ∈ powers, (σ ^ k) x = x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / w)
  refine ⟨(Finset.range (N + orderOf t)).filter (fun k => 0 < k ∧ t ^ k ≠ 1),
    fun k hk => (Finset.mem_filter.mp hk).2, ?_⟩
  intro e he h D σ x hx
  refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, he, ?_⟩, hx⟩
  · split at h
    · have hlt : (e : ℝ) < (N : ℝ) :=
        lt_trans ((lt_div_iff₀ hw).mpr (by rwa [mul_comm])) hN
      have : e < N := by exact_mod_cast hlt
      omega
    · omega
  · intro hpow
    have hd := orderOf_dvd_of_pow_eq_one hpow
    split at h
    · rename_i hzero
      rw [hzero, zero_dvd_iff] at hd
      omega
    · exact (Nat.not_le_of_gt h) (Nat.le_of_dvd he hd)

end Q473Plus.Cad
