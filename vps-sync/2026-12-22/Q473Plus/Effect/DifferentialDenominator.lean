import Mathlib

namespace Q473Plus.Effect.Degree

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem differential_denominator (A : Subring K) (O : ValuationSubring K)
    (ha : A ≤ O.toSubring)
    (clear : ∀ t : K, t ∈ O → ∃ s : K, s ∈ A ∧ s*t ∈ A ∧ s ≠ 0 ∧ s⁻¹ ∈ O)
    (f : KaehlerDifferential k K →ₗ[K] K)
    (reg : ∀ x ∈ A, f (KaehlerDifferential.D k K x) ∈ A)
    (y : K) (hy : y ∈ O) : f (KaehlerDifferential.D k K y) ∈ O := by
  obtain ⟨s, hs, hsy, hn, hi⟩ := clear y hy
  have h : f (KaehlerDifferential.D k K (s * y)) ∈ O := ha (reg _ hsy)
  rw [Derivation.leibniz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  have h' := O.toSubring.sub_mem h (O.toSubring.mul_mem hy (ha (reg _ hs)))
  rw [add_sub_cancel_right] at h'
  have result := O.toSubring.mul_mem hi h'
  rwa [← mul_assoc, inv_mul_cancel₀ hn, one_mul] at result

end Q473Plus.Effect.Degree


