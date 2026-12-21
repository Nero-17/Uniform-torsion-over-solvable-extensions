import Mathlib

namespace Q473Plus.Cad

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Image of multiplication by the j-th power in the truncated local ring.
For k = 1 this is the j-th graded layer. For j = 1 it is the ideal
of elements with zero residue in the truncation of length k+1. -/
noncomputable def volumePowerMap (t : R) (j k : ℕ) :
    R →ₗ[R] R ⧸ (Ideal.span {t} : Ideal R) ^ (j + k) :=
  ((Ideal.span {t} : Ideal R) ^ (j + k)).mkQ.comp
    (LinearMap.mul R R (t ^ j))

theorem volumePowerMap_kernel (t : R) (ht : t ≠ 0) (j k : ℕ) :
    LinearMap.ker (volumePowerMap t j k) = (Ideal.span {t} : Ideal R) ^ k := by
  ext x
  rw [LinearMap.mem_ker]
  change ((Ideal.span {t} : Ideal R) ^ (j + k)).mkQ (t ^ j * x) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    pow_add]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, mul_left_cancel₀ (pow_ne_zero j ht) (by rw [ha, mul_assoc])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, (mul_assoc _ _ _).symm⟩

noncomputable def volumePowerEquiv (t : R) (ht : t ≠ 0) (j k : ℕ) :
    (R ⧸ (Ideal.span {t} : Ideal R) ^ k) ≃ₗ[R]
       LinearMap.range (volumePowerMap t j k) := by
  have e := (volumePowerMap t j k).quotKerEquivRange
  rw [volumePowerMap_kernel t ht j k] at e
  exact e

noncomputable def volumeGradedResidue (t : R) (ht : t ≠ 0) (j : ℕ) :
    (R ⧸ (Ideal.span {t} : Ideal R)) ≃ₗ[R]
      LinearMap.range (volumePowerMap t j 1) := by
  have e := volumePowerEquiv t ht j 1
  rw [pow_one] at e
  exact e

#print axioms volumeGradedResidue
end Q473Plus.Cad
