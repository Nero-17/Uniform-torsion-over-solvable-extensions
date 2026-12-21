import Mathlib
namespace Audit.G82
theorem coprime_inverse_three_pow (d u : ℕ) (hc : Nat.Coprime d 3) :
    ∃ k t : ℕ, k * d = 1 + t * 3 ^ u := by
  have hd : d ≠ 0 := by
    intro h
    subst d
    norm_num at hc
  by_cases h : u = 0
  · subst u
    refine ⟨1, d - 1, ?_⟩
    simp only [pow_zero, one_mul, mul_one]
    omega
  have hm : 1 < 3 ^ u := one_lt_pow₀ (by decide) h
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime d (3 ^ u)).2 (hc.pow_right u)
  let k := (↑(v⁻¹) : ZMod (3 ^ u)).val
  have he : ((k * d : ℕ) : ZMod (3 ^ u)) = 1 := by
    rw [Nat.cast_mul, ← hv]
    simp [k]
  have hr : k * d % 3 ^ u = 1 := by
    have hval := congrArg ZMod.val he
    simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm] using hval
  refine ⟨k, k * d / 3 ^ u, ?_⟩
  have hh := Nat.mod_add_div (k * d) (3 ^ u)
  rw [hr, Nat.mul_comm (3 ^ u)] at hh
  exact hh.symm
end Audit.G82
