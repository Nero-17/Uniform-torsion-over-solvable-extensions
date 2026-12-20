import Q473Plus.Lie.WeightIntegral

namespace Q473Plus.Lie.Sharp

theorem local_prime {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
    [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] (O : LocalIntegers p L) :
    ¬ IsUnit (p : O.V) ∧ (p : O.V) ≠ 0 := by
  let i : Fin (Module.finrank ℚ_[p] L) := ⟨0, Module.finrank_pos⟩
  have coord (x : O.V) :
      O.basis.coord i ((p : O.V) * x) = (p : ℤ_[p]) * O.basis.coord i x := by
    have e : (p : O.V) * x = (p : ℤ_[p]) • x := by
      rw [Algebra.smul_def, map_natCast]
    rw [e, map_smul, smul_eq_mul]
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := (show (p : O.V) ∣ O.basis i from hp.dvd)
    have e := congrArg (O.basis.coord i) hx
    rw [coord] at e
    have e' : (1 : ℤ_[p]) = p * O.basis.coord i x := by
      simpa [Module.Basis.coord_apply] using e
    have ez := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) e'
    simpa using ez
  · intro hp
    have e := coord (O.basis i)
    have hz : (p : ℤ_[p]) = 0 := by
      simpa [hp, Module.Basis.coord_apply] using e.symm
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hz

end Q473Plus.Lie.Sharp
