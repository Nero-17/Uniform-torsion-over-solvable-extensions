import Q473Plus.Effect.MaxDenominator

namespace Q473Plus.Effect.Degree

variable {K : Type} [Field K] (A : Subring K)

theorem denominator_principal (y : K) (P : Ideal A) [P.IsPrime]
    (h : P = denominatorIdeal A y) (z w : A) (hz : z ∈ P) (hw : w ∉ P)
    (he : (w : K) = (z : K) * y) (B : Type) [CommRing B] [Algebra A B]
    [IsLocalization.AtPrime B P] [IsLocalRing B] :
    IsLocalRing.maximalIdeal B = Ideal.span {algebraMap A B z} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P B]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · intro a ha
    rw [h] at ha
    let b : A := ⟨(a : K) * y, ha⟩
    have eq : a * w = z * b := by
      apply Subtype.ext
      change (a : K) * (w : K) = (z : K) * ((a : K) * y)
      rw [he, mul_left_comm]
    have unit : IsUnit (algebraMap A B w) :=
      IsLocalization.map_units B (⟨w, hw⟩ : P.primeCompl)
    obtain ⟨u, hu⟩ := unit.exists_right_inv
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    refine ⟨algebraMap A B b * u, ?_⟩
    rw [← mul_assoc, ← map_mul, ← eq, map_mul, mul_assoc, hu, mul_one]
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ hz

end Q473Plus.Effect.Degree

