import Mathlib
namespace Q473Plus.Effect.Payload
open scoped nonZeroDivisors
open IsLocalRing
variable {R : Type*} [CommRing R] {J : Ideal R} {a : R} {n : ℕ}

theorem cartier_root_local [IsLocalRing R] (hn : 0 < n) (ha : a ∈ R⁰)
    (h : J ^ n = Ideal.span {a}) : ∃ x ∈ R⁰, J = Ideal.span {x} := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    rw [pow_succ'] at h
    have hnot : ¬ J * J ^ n ≤ Ideal.span {a} * maximalIdeal R := by
      intro le
      obtain ⟨z,hz,he⟩ := Ideal.mem_span_singleton_mul.mp
        (le (show a ∈ J * J ^ n by rw [h]; exact Ideal.subset_span (Set.mem_singleton a)))
      have hz1 : z = 1 := (isRegular_iff_mem_nonZeroDivisors.mpr ha).1 (he.trans (mul_one a).symm)
      exact (mem_nonunits_iff.mp ((mem_maximalIdeal z).mp hz)) (hz1.symm ▸ isUnit_one)
    rw [Ideal.mul_le] at hnot
    push Not at hnot
    obtain ⟨x,hx,y,hy,hxy⟩ := hnot
    have dvd (z : R) (hz : z ∈ J) : a ∣ z * y :=
      Ideal.mem_span_singleton.mp (h ▸ Ideal.mul_mem_mul hz hy)
    obtain ⟨u,hu⟩ := dvd x hx
    have unit : IsUnit u := by
      by_contra hnu
      exact hxy (Ideal.mem_span_singleton_mul.mpr ⟨u, (mem_maximalIdeal u).mpr
        (mem_nonunits_iff.mpr hnu), hu.symm⟩)
    have reg : x ∈ R⁰ ∧ y ∈ R⁰ := mul_mem_nonZeroDivisors.mp
      (hu.symm ▸ mul_mem_nonZeroDivisors.mpr ⟨ha,unit.mem_nonZeroDivisors⟩)
    refine ⟨x,reg.1,le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))⟩
    intro z hz
    obtain ⟨t,ht⟩ := dvd z hz
    obtain ⟨v,hv⟩ := unit.exists_right_inv
    apply Ideal.mem_span_singleton.mpr
    refine ⟨v*t,(isRegular_iff_mem_nonZeroDivisors.mpr reg.2).2 ?_⟩
    calc
      z * y = a * t := ht
      _ = a * (u*v) * t := by rw [hv,mul_one]
      _ = x * (v*t) * y := by rw [← mul_assoc,← hu]; ring

theorem cartier_root_atPrime (hn : 0 < n) (ha : a ∈ R⁰)
    (h : J ^ n = Ideal.span {a}) (P : Ideal R) [P.IsPrime] :
    ∃ x ∈ (Localization.AtPrime P)⁰,
      J.map (algebraMap R (Localization.AtPrime P)) = Ideal.span {x} := by
  apply cartier_root_local (a := algebraMap R (Localization.AtPrime P) a) hn
  · exact IsLocalization.nonZeroDivisors_le_comap P.primeCompl (Localization.AtPrime P) ha
  · rw [← Ideal.map_pow, h, Ideal.map_span, Set.image_singleton]
end Q473Plus.Effect.Payload
