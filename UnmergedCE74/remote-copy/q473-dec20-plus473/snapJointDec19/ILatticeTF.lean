import ITatePadic

namespace Q473.ITateProd

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

theorem tower_tf : Module.IsTorsionFree ℤ_[p] (tower ℤ_[p] p M) := by
  have cancel (x : tower ℤ_[p] p M) (h : (p : ℤ_[p]) • x = 0) : x = 0 := by
    apply Subtype.ext
    funext n
    have hn : (p : ℤ_[p]) • x.val (n+1) = 0 :=
      congrArg (fun y : tower ℤ_[p] p M => y.val (n+1)) h
    rw [Nat.cast_smul_eq_nsmul, x.property.2 n] at hn
    exact hn
  have cancelPow (k : ℕ) (x : tower ℤ_[p] p M)
      (h : (p : ℤ_[p]) ^ k • x = 0) : x = 0 := by
    induction k with
    | zero => simpa only [pow_zero, one_smul] using h
    | succ k ih =>
      rw [pow_succ', mul_smul] at h
      exact ih (cancel _ h)
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a x h
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  apply cancelPow a.valuation x
  rw [PadicInt.unitCoeff_spec ha, mul_smul] at h
  have hu := congrArg (fun y : tower ℤ_[p] p M =>
    (↑((PadicInt.unitCoeff ha)⁻¹) : ℤ_[p]) • y) h
  change (↑((PadicInt.unitCoeff ha)⁻¹) : ℤ_[p]) •
    ((PadicInt.unitCoeff ha : ℤ_[p]) • ((p : ℤ_[p]) ^ a.valuation • x)) =
    (↑((PadicInt.unitCoeff ha)⁻¹) : ℤ_[p]) • (0 : tower ℤ_[p] p M) at hu
  rw [← mul_smul, Units.inv_mul, one_smul, smul_zero] at hu
  exact hu

theorem tower_free [Module.Finite ℤ_[p] (tower ℤ_[p] p M)] :
    Module.Free ℤ_[p] (tower ℤ_[p] p M) := by
  letI : Module.IsTorsionFree ℤ_[p] (tower ℤ_[p] p M) := tower_tf
  exact Module.free_of_finite_type_torsion_free'

end Q473.ITateProd
