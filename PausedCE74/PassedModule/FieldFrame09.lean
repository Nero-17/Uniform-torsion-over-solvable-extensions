import CommonOver06
import IntegralSpan06

namespace Q473Plus.Lie.Primes
open Matrix

theorem fieldFrame09 {p : ℕ} [Fact p.Prime] {N J : Type}
    [Fintype N] [DecidableEq N] [Fintype J]
    (H : J → Matrix N N ℤ) (P Q : Matrix N N ℤ) (inv : Q * P = 1)
    (E : Subalgebra ℂ (Matrix N N ℂ))
    (betti : ∀ s, (Int.castRingHom ℂ).mapMatrix (H s) ∈ E) :
    ∃ (L : Type) (_ : Field L) (f : ℂ →+* L) (j : ℚ_[p] →+* L),
      Function.Injective j ∧
      (∀ a : ℚ, j (algebraMap ℚ ℚ_[p] a) = f (algebraMap ℚ ℂ a)) ∧
      ∀ c : J → ℚ_[p],
        j.mapMatrix ((Int.castRingHom ℚ_[p]).mapMatrix Q *
          (∑ s, c s • (Int.castRingHom ℚ_[p]).mapMatrix (P * H s * Q)) *
          (Int.castRingHom ℚ_[p]).mapMatrix P) ∈
          Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ))) := by
  obtain ⟨L, inst, f, j, _, hj, comm⟩ := commonComplexOver06 ℚ_[p]
  letI : Field L := inst
  refine ⟨L, inst, f, j, hj, comm, ?_⟩
  intro c
  let h : Matrix N N ℤ →+* Matrix N N ℚ_[p] := (Int.castRingHom ℚ_[p]).mapMatrix
  have undo (s : J) : h Q * h (P * H s * Q) * h P = h (H s) := by
    rw [← map_mul, ← map_mul]
    congr 1
    simp only [← mul_assoc, inv, one_mul]
    rw [mul_assoc, inv, mul_one]
  apply integral_span_transfer06 j f (Set.range H) E
  · rintro A ⟨s, rfl⟩
    exact betti s
  · change h Q * (∑ s, c s • h (P * H s * Q)) * h P ∈ _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Submodule.sum_mem
    intro s _
    rw [mul_smul_comm, smul_mul_assoc, undo]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H s, ⟨s, rfl⟩, rfl⟩)

end Q473Plus.Lie.Primes

