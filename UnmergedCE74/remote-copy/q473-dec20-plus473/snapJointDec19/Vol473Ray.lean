import CE74TowerVolume53

namespace CEVolume

open scoped Classical

theorem rayLocalDivisibility {R : Type*} [CommRing R]
    (z f : R) (m : ℕ)
    (ε e s w : ℝ) (finite marked : Prop)
    (hε : 0 < ε) (he : 1 ≤ e) (hs : 0 < s) (hw : 0 ≤ w)
    (hm : ε * w < 1 → (if finite then e < s else ε * e * w < 1) → marked)
    (outside : IsUnit z ∨ ∃ a : ℕ, z ^ a ∣ f ∧
      (m : ℝ) * (ε * e * w + (if finite ∧ ε * w < 1 then e / s else 0) +
        (if marked then e else 0)) ≤ (a : ℝ)) :
    z ^ m ∣ f := by
  rcases outside with h | ⟨a, h, ha⟩
  · exact (h.pow m).dvd
  have hma : (m : ℝ) ≤ (a : ℝ) := by
    apply le_trans _ ha
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (zeros ε e s w finite marked hε he hs hw hm)
        (Nat.cast_nonneg (α := ℝ) m)
  exact dvd_trans (pow_dvd_pow z (by exact_mod_cast hma : m ≤ a)) h

end CEVolume
