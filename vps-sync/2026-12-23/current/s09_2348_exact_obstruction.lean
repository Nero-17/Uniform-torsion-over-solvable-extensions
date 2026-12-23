import Q473.Main.Fixed

namespace Q473.Main

theorem exact_obstruction_2348 {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G → (A ≃+ A)) {p : ℕ} (hp : p.Prime) (h H n : ℕ) :
    let E := H * n * 2 ^ h
    (∃ x : A, fixedAt ρ h x ∧ (∃ m : ℕ, (p ^ m) • x = 0) ∧ (p ^ E) • x ≠ 0) ↔
    ∃ y : A, fixedAt ρ h y ∧ addOrderOf y = p ^ (E + 1) := by
  intro E
  constructor
  · rintro ⟨x, hf, ⟨m, hm⟩, hx⟩
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm)
    have he : E < k := by
      by_contra! hle
      apply hx
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
      rw [hk]
      exact pow_dvd_pow _ hle
    let d := k - (E + 1)
    have hd : E + 1 + d = k := by unfold d; omega
    refine ⟨(p ^ d) • x, ?_, ?_⟩
    · intro σ hσ
      rw [map_nsmul, hf σ hσ]
    · have kill : (p ^ (E + 1)) • ((p ^ d) • x) = 0 := by
        rw [← mul_smul, ← pow_add, hd]
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hk])
      obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp).mp
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)
      have hkill : (p ^ j) • ((p ^ d) • x) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hj'])
      rw [← mul_smul, ← pow_add] at hkill
      have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
      rw [hk] at hdiv
      have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdiv
      have hkj : k ≤ j + d := by
        by_contra! hlt
        exact (not_lt_of_ge hle) (pow_lt_pow_right₀ hp.one_lt hlt)
      rw [hj', show j = E + 1 by omega]
  · rintro ⟨y, hf, hy⟩
    refine ⟨y, hf, ⟨E + 1, addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hy])⟩, ?_⟩
    intro hz
    have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    rw [hy] at hdiv
    exact (not_lt_of_ge (Nat.le_of_dvd (pow_pos hp.pos _) hdiv))
      (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self E))

end Q473.Main
