import Mathlib

namespace Q473.CE74

theorem primitive_ray_change {L V : Type*} [AddCommGroup L] [AddCommGroup V]
    [Module ℝ V] (ι : L →+ V) (H : AddSubgroup L) [Finite (L ⧸ H)]
    (v : L) (primitive : ∀ x : L, (∃ t : ℝ, ι x = t • ι v) ↔ ∃ z : ℤ, x = z • v) :
    ∃ e : ℕ, 0 < e ∧ e • v ∈ H ∧ (∀ n : ℕ, 0 < n → n • v ∈ H → e ≤ n) ∧
      (∀ x : L, (x ∈ H ∧ ∃ t : ℝ, ι x = t • ι v) ↔ ∃ z : ℤ, x = z • (e • v)) ∧
      (∀ y : V, (∃ t : ℝ, 0 ≤ t ∧ y = t • ι (e • v)) ↔
        ∃ t : ℝ, 0 ≤ t ∧ y = t • ι v) := by
  let q := QuotientAddGroup.mk' H
  let e := addOrderOf (q v)
  have he : 0 < e := addOrderOf_pos _
  have hz (z : ℤ) : z • v ∈ H ↔ (e : ℤ) ∣ z := by
    rw [show e = addOrderOf (q v) from rfl, addOrderOf_dvd_iff_zsmul_eq_zero,
      ← map_zsmul]
    exact (QuotientAddGroup.eq_zero_iff (z • v)).symm
  have ev : e • v ∈ H := by
    simpa using (hz (e : ℤ)).mpr dvd_rfl
  refine ⟨e, he, ev, ?_, ?_, ?_⟩
  · intro n hn h
    have hd := (hz (n : ℤ)).mp (by simpa using h)
    exact Nat.le_of_dvd hn (by exact_mod_cast hd)
  · intro x
    rw [primitive x]
    constructor
    · rintro ⟨h, z, rfl⟩
      obtain ⟨k, hk⟩ := (hz z).mp h
      refine ⟨k, ?_⟩
      rw [hk, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
    · rintro ⟨z, rfl⟩
      refine ⟨H.zsmul_mem ev z, z * (e : ℤ), ?_⟩
      rw [mul_smul, Nat.cast_smul_eq_nsmul]
  · intro y
    have hp : 0 < (e : ℝ) := by exact_mod_cast he
    have hmap : ι (e • v) = (e : ℝ) • ι v := by rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    rw [hmap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t * e, mul_nonneg ht hp.le, (mul_smul _ _ _).symm⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / e, div_nonneg ht hp.le, ?_⟩
      rw [← mul_smul, div_mul_cancel₀ _ hp.ne']

end Q473.CE74
#print axioms Q473.CE74.primitive_ray_change
