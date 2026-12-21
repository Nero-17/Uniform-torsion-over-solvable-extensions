import CommonOver06
import IntegralSpan06

namespace Q473Plus.Lie.Primes
open Matrix

variable {F N J : Type} [Field F] [Fintype N] [DecidableEq N] [Fintype J]

/-- The local frame can have arbitrary field entries. Only H is integral. -/
theorem fieldFrame_loc11 (H : J → Matrix N N ℤ) (P Q : Matrix N N F)
    (inv : Q * P = 1) (A : Set (Matrix N N F))
    (cover : ∀ z ∈ A, ∃ c : J → F,
      z = ∑ s, c s • (P * (H s).map (Int.castRingHom F) * Q)) :
    ∀ z ∈ A, ∃ c : J → F,
      Q * z * P = ∑ s, c s • (H s).map (Int.castRingHom F) := by
  intro z hz
  obtain ⟨c, rfl⟩ := cover z hz
  refine ⟨c, ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc Q (P * _) Q, ← Matrix.mul_assoc Q P,
    inv, one_mul, Matrix.mul_assoc, inv, mul_one]

theorem fieldFrame_compare11 [CharZero F] (H : J → Matrix N N ℤ)
    (P Q : Matrix N N F) (inv : Q * P = 1) (A : Set (Matrix N N F))
    (cover : ∀ z ∈ A, ∃ c : J → F,
      z = ∑ s, c s • (P * (H s).map (Int.castRingHom F) * Q))
    (E : Subalgebra ℂ (Matrix N N ℂ))
    (betti : ∀ s, (H s).map (Int.castRingHom ℂ) ∈ E) :
    ∃ (L : Type) (_ : Field L) (f : ℂ →+* L) (j : F →+* L),
      Function.Injective j ∧
      (∀ a : ℚ, j (algebraMap ℚ F a) = f (algebraMap ℚ ℂ a)) ∧
      ∀ z ∈ A, j.mapMatrix (Q * z * P) ∈
        Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ))) := by
  obtain ⟨L, inst, f, j, _, hj, comm⟩ := commonComplexOver06 F
  letI : Field L := inst
  refine ⟨L, inst, f, j, hj, comm, ?_⟩
  intro z hz
  obtain ⟨c, hc⟩ := fieldFrame_loc11 H P Q inv A cover z hz
  apply integral_span_transfer06 j f (Set.range H) E
  · rintro B ⟨s, rfl⟩
    exact betti s
  · rw [hc]
    refine Submodule.sum_mem _ fun s _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H s, ⟨s, rfl⟩, rfl⟩)

end Q473Plus.Lie.Primes

