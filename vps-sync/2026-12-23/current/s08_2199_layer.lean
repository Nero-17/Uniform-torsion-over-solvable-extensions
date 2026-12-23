import Mathlib

open scoped Pointwise

namespace Q473.CE74.Layer2199

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

/-- The denominator is pulled back along the inclusion of the current layer. -/
noncomputable abbrev nextLayer (D : Submodule ℤ_[p] M) (a : ℕ) :
    Submodule ℤ_[p] ↥((p : ℤ_[p]) ^ a • D) :=
  ((p : ℤ_[p]) ^ (a + 1) • D).comap ((p : ℤ_[p]) ^ a • D).subtype

theorem deep (D : Submodule ℤ_[p] M) (a : ℕ)
    (y : ↥((p : ℤ_[p]) ^ a • D) ⧸ nextLayer D a) :
    (p : ℤ_[p]) • y = 0 := by
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    change (p : ℤ_[p]) • (x : M) ∈ (p : ℤ_[p]) ^ (a + 1) • D
    obtain ⟨d, hd, he⟩ :=
      (Submodule.mem_smul_pointwise_iff_exists (x : M) ((p : ℤ_[p]) ^ a) D).mp x.property
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ D).mpr ⟨d, hd, ?_⟩
    rw [pow_succ', mul_smul, he]

end Q473.CE74.Layer2199
