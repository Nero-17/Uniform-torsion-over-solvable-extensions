import Mathlib

/-! Detecting a nontrivial Weil pairing after passing above the polarisation denominator. -/

namespace Q473.Division

variable {X D U : Type*} [AddCommGroup X] [AddCommGroup D] [CommGroup U]
    {d n p m : ℕ}

/-- An element of order greater than the denominator survives the polarisation. -/
theorem polarisation_ne_zero_of_lt_addOrderOf (pol : X →+ D) (μ : D →+ X)
    (hcomp : ∀ x, μ (pol x) = d • x) (hd : 0 < d)
    (x : X) (hlt : d < addOrderOf x) : pol x ≠ 0 := by
  intro hz
  have hk : d • x = 0 := by rw [← hcomp x, hz, map_zero]
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk))

/-- Only separation in the dual variable at the chosen torsion level is needed. -/
theorem exists_nontrivial_polarised_pairing_of_order (pol : X →+ D) (μ : D →+ X)
    (hcomp : ∀ x, μ (pol x) = d • x) (hd : 0 < d) (hlt : d < n)
    (t : X → D → U)
    (hsep : ∀ z, n • z = 0 → z ≠ 0 → ∃ y, n • y = 0 ∧ t y z ≠ 1)
    (hroot : ∀ y z, n • y = 0 → n • z = 0 → t y z ^ n = 1)
    (x : X) (hx : addOrderOf x = n) :
    ∃ y : X, n • y = 0 ∧ t y (pol x) ≠ 1 ∧ t y (pol x) ^ n = 1 := by
  have hne := polarisation_ne_zero_of_lt_addOrderOf pol μ hcomp hd x (by rwa [hx])
  have hkill : n • pol x = 0 := by
    rw [← map_nsmul, ← hx, addOrderOf_nsmul_eq_zero, map_zero]
  obtain ⟨y, hy, hval⟩ := hsep (pol x) hkill hne
  exact ⟨y, hy, hval, hroot y (pol x) hy hkill⟩

/-- The prime-power level supplies a nonidentity root even when p divides d. -/
theorem exists_nontrivial_polarised_pairing (pol : X →+ D) (μ : D →+ X)
    (hcomp : ∀ x, μ (pol x) = d • x) (hd : 0 < d) (hlt : d < p ^ m)
    (t : X → D → U)
    (hsep : ∀ z, p ^ m • z = 0 → z ≠ 0 → ∃ y, p ^ m • y = 0 ∧ t y z ≠ 1)
    (hroot : ∀ y z, p ^ m • y = 0 → p ^ m • z = 0 → t y z ^ (p ^ m) = 1)
    (x : X) (hx : addOrderOf x = p ^ m) :
    ∃ y : X, p ^ m • y = 0 ∧ t y (pol x) ≠ 1 ∧ t y (pol x) ^ (p ^ m) = 1 :=
  exists_nontrivial_polarised_pairing_of_order pol μ hcomp hd hlt t hsep hroot x hx

/-- Additivity in the first variable on the torsion layer alone gives the root bound. -/
theorem pairing_pow_eq_one_of_additive_on_torsion (t : X → D → U)
    (hadd : ∀ a b z, n • a = 0 → n • b = 0 → n • z = 0 →
      t (a + b) z = t a z * t b z)
    (y : X) (z : D) (hy : n • y = 0) (hz : n • z = 0) : t y z ^ n = 1 := by
  have hzero : t 0 z = 1 := by
    have heq := hadd 0 0 z (smul_zero _) (smul_zero _) hz
    rw [zero_add] at heq
    exact mul_left_cancel (show t 0 z * t 0 z = t 0 z * 1 by rw [← heq, mul_one])
  have hpow (k : ℕ) : t (k • y) z = t y z ^ k := by
    induction k with
    | zero => rw [zero_smul, pow_zero, hzero]
    | succ k ih =>
      have hk : n • (k • y) = 0 := by rw [smul_comm, hy, smul_zero]
      rw [succ_nsmul, hadd _ _ z hk hy hz, ih, pow_succ]
  rw [← hpow, hy, hzero]

end Q473.Division
