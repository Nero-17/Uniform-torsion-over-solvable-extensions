import Mathlib

namespace Q473.Lift1361

theorem lift (p : ℕ) (hp : p.Prime) (h : p % 4 = 1) :
    ∃ a c : ℤ, (p : ℤ)^2 ∣ a^2 + 1 ∧ (p : ℤ)^2 ∣ 2*a*c + 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  let x : ℤ := r.val
  have hx : (p : ℤ) ∣ x^2 + 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [x, pow_two, ← hr]
  obtain ⟨k, hk⟩ := hx
  let t : ℤ := (p : ℤ) / 2 + 1
  have ht : 2*t = (p : ℤ) + 1 := by unfold t; omega
  let a := x + (p : ℤ)*x*k*t
  have ha : (p : ℤ)^2 ∣ a^2 + 1 := by
    refine ⟨-k + ((p : ℤ)+1)*k^2 + x^2*k^2*t^2, ?_⟩
    unfold a
    linear_combination (1 + (p : ℤ)*k*((p : ℤ)+1))*hk + (p : ℤ)*k*x^2*ht
  refine ⟨a, a * (t + (p : ℤ)*(t-1)), ha, ?_⟩
  obtain ⟨b, hb⟩ := ha
  refine ⟨b + a^2, ?_⟩
  linear_combination hb + ((p : ℤ)+1)*a^2*ht

end Q473.Lift1361
