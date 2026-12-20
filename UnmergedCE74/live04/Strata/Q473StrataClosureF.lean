import Mathlib

namespace Q473Plus.Effect.FiniteProof.Lift19

open Polynomial

variable (R : Type*) [CommRing R] [IsDomain R] {K L : Type*}
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L]

private theorem clearFiniteCoefficients21 (p : K[X]) (s : Finset ℕ) :
    ∃ d : R, d ≠ 0 ∧ ∀ i ∈ s, ∃ a : R,
      algebraMap R K a = algebraMap R K d * p.coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert n s _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨a,b,hb⟩ := IsFractionRing.div_surjective R (p.coeff n)
    have bn : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.property
    have bk : algebraMap R K (b : R) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr bn
    refine ⟨d * b.val, mul_ne_zero hd bn, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · refine ⟨d * a, ?_⟩
      rw [map_mul, map_mul, ← hb]
      field_simp
    · obtain ⟨c,hc⟩ := h i hi
      refine ⟨b.val * c, ?_⟩
      rw [map_mul, map_mul, hc]
      ring

/-- The same relative primitive element used by primitiveReadWithDegree21.
The leading numerator is the common denominator, so the principal open
where its image is nonzero also preserves the degree. -/
theorem primitiveCoefficientData21 (z : algebraicClosure K L) :
    ∃ (d : R) (a : ℕ → R), d ≠ 0 ∧ algebraMap R K d ≠ 0 ∧
      a (minpoly K z).natDegree = d ∧
      (∀ i, algebraMap R K (a i) = algebraMap R K d * (minpoly K z).coeff i) ∧
      (∀ i, (minpoly K z).natDegree < i → a i = 0) := by
  classical
  let p := minpoly K z
  obtain ⟨d,hd,h⟩ := clearFiniteCoefficients21 R p p.support
  have hall : ∀ i, ∃ a : R, algebraMap R K a = algebraMap R K d * p.coeff i := by
    intro i
    by_cases hi : i ∈ p.support
    · exact h i hi
    · exact ⟨0, by rw [map_zero, notMem_support_iff.mp hi, mul_zero]⟩
  choose a ha using hall
  have inj := IsFractionRing.injective R K
  refine ⟨d,a,hd,(map_ne_zero_iff _ inj).mpr hd,?_,ha,?_⟩
  · apply inj
    change algebraMap R K (a p.natDegree) = _
    have hm : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
    rw [ha, hm.coeff_natDegree, mul_one]
  · intro i hi
    apply inj
    rw [ha, coeff_eq_zero_of_natDegree_lt hi, mul_zero, map_zero]

end Q473Plus.Effect.FiniteProof.Lift19
