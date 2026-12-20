import Mathlib

namespace Q473.ITateProd

theorem residue_smul {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    {n : ℕ} {x : M} (hx : p^n • x = 0) {a b : ℕ}
    (h : (a : ZMod (p^n)) = (b : ZMod (p^n))) : a • x = b • x := by
  have reduce (k : ℕ) : k • x = (k % (p^n)) • x := by
    calc
      _ = (k % (p^n) + p^n * (k / (p^n))) • x := by rw [Nat.mod_add_div]
      _ = _ := by rw [add_smul, Nat.mul_comm (p^n), mul_smul, hx, smul_zero, add_zero]
  have he : a % (p^n) = b % (p^n) := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  rw [reduce a, reduce b, he]

theorem reduce_val {p : ℕ} [Fact p.Prime] {n m : ℕ} (h : n ≤ m) (a : ℤ_[p]) :
    ((PadicInt.toZModPow m a).val : ZMod (p^n)) = PadicInt.toZModPow n a := by
  let k := (PadicInt.toZModPow m a).val
  have hd : (p : ℤ_[p]) ^ m ∣ (k : ℤ_[p]) - a := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, sub_eq_zero]
    exact ZMod.natCast_zmod_val _
  have hn : (p : ℤ_[p]) ^ n ∣ (k : ℤ_[p]) - a := dvd_trans (pow_dvd_pow _ h) hd
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, map_natCast, sub_eq_zero] at hn
  exact hn

end Q473.ITateProd
