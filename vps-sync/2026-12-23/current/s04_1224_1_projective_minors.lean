import Mathlib

namespace Q473.ProjectiveMinors1224
open Matrix

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]

def Cross (P Q : Matrix I I K) : Prop :=
  ∀ i j k l, P i j * Q k l = P k l * Q i j

theorem criterion (Aij Ajk Aik : Matrix I I K)
    (hi : IsUnit Aij) (hj : IsUnit Ajk) (hk : IsUnit Aik) :
    Cross (Ajk * Aij) Aik ↔ ∃ c : K, c ≠ 0 ∧ Ajk * Aij = c • Aik := by
  constructor
  · intro h
    have hex : ∃ k l, Aik k l ≠ 0 := by
      by_contra! hz
      exact hk.ne_zero (Matrix.ext hz)
    obtain ⟨k, l, hkl⟩ := hex
    let c := (Ajk * Aij) k l / Aik k l
    have he : Ajk * Aij = c • Aik := by
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul]
      unfold c
      rw [div_mul_eq_mul_div, eq_div_iff hkl]
      exact h i j k l
    refine ⟨c, ?_, he⟩
    intro hc
    exact (hj.mul hi).ne_zero (he.trans (by rw [hc, zero_smul]))
  · rintro ⟨c, _, he⟩
    rw [he]
    intro i j k l
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

theorem action_ne_zero {M : Matrix I I K} (h : IsUnit M)
    {v : I → K} (hv : v ≠ 0) : M *ᵥ v ≠ 0 := by
  obtain ⟨u, rfl⟩ := h
  intro hz
  apply hv
  calc
    v = (↑(u⁻¹) * (↑u : Matrix I I K)) *ᵥ v := by rw [Units.inv_mul, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hz, mulVec_zero]

theorem triple (Aij Ajk Aik : Matrix I I K)
    (hi : IsUnit Aij) (hj : IsUnit Ajk) (hk : IsUnit Aik)
    (h : Cross (Ajk * Aij) Aik) (v : I → K) (hv : v ≠ 0) :
    Projectivization.mk K (Ajk *ᵥ (Aij *ᵥ v))
        (action_ne_zero hj (action_ne_zero hi hv)) =
      Projectivization.mk K (Aik *ᵥ v) (action_ne_zero hk hv) := by
  obtain ⟨c, _, he⟩ := (criterion Aij Ajk Aik hi hj hk).mp h
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨c, by rw [mulVec_mulVec, he, Matrix.smul_mulVec]⟩

end Q473.ProjectiveMinors1224
