import Mathlib

namespace Q473.CE74.LogTerm2235
variable {p : ℕ} [Fact p.Prime]

private theorem denominator (m : ℕ) :
    ((↑(m + 1) : ℤ_[p])) ∣ ((p : ℤ_[p]) ^ 2) ^ m := by
  let n : ℤ_[p] := ↑(m + 1)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hv : n.valuation = multiplicity p (m + 1) := by
    change ((↑(↑(m + 1) : ℤ_[p]) : ℚ_[p]).valuation).toNat = _
    rw [PadicInt.coe_natCast, Padic.valuation_natCast, Int.toNat_natCast]
  have hl := multiplicity_le_nat_log (p := p) (m + 1)
  have ht := Nat.log_lt_self p (Nat.succ_ne_zero m)
  have hh : n.valuation ≤ 2 * m := by
    rw [hv]
    exact hl.trans ((Nat.le_of_lt_succ ht).trans (show m ≤ 2 * m by omega))
  change n ∣ _
  rw [← pow_mul]
  calc
    n = (PadicInt.unitCoeff hn : ℤ_[p]) * (p : ℤ_[p]) ^ n.valuation :=
      PadicInt.unitCoeff_spec hn
    _ ∣ 1 * (p : ℤ_[p]) ^ (2 * m) :=
      mul_dvd_mul (show (PadicInt.unitCoeff hn : ℤ_[p]) ∣ 1 from
        ⟨↑((PadicInt.unitCoeff hn)⁻¹), by simp⟩) (pow_dvd_pow _ hh)
    _ = _ := one_mul _

theorem logterm {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (T S : Module.End ℤ_[p] M) (v w : M) (k : ℕ)
    (hT : T = (p : ℤ_[p]) ^ 2 • S) (hv : T v = (p : ℤ_[p]) ^ k • w)
    (m : ℕ) :
    ∃! z : M, (T ^ (m + 1)) v = (m + 1) • ((p : ℤ_[p]) ^ k • z) := by
  obtain ⟨a, ha⟩ := denominator (p := p) m
  have eq : (T ^ (m + 1)) v =
      (m + 1) • ((p : ℤ_[p]) ^ k • (a • (S ^ m) w)) := by
    rw [pow_succ]
    change (T ^ m) (T v) = _
    rw [hv, hT, smul_pow, ha]
    change ((↑(m + 1) : ℤ_[p]) * a) • ((S ^ m) ((p : ℤ_[p]) ^ k • w)) = _
    rw [map_smul, mul_smul, Nat.cast_smul_eq_nsmul, smul_comm a]
  refine ⟨_, eq, ?_⟩
  intro z hz
  have h := hz.symm.trans eq
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul ℤ_[p]] at h
  have hn : (↑(m + 1) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  exact smul_right_injective M (pow_ne_zero k (NeZero.ne (p : ℤ_[p])))
    (smul_right_injective M hn h)

#print axioms logterm
end Q473.CE74.LogTerm2235
