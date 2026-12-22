import Mathlib
namespace Q473Plus.Effect.Payload
open scoped nonZeroDivisors
open IsLocalRing
variable {R : Type*} [CommRing R] {J : Ideal R} {a : R} {n : ℕ}

theorem cartier_root_neighborhood (hn : 0 < n) (ha : a ∈ R⁰)
    (h : J ^ n = Ideal.span {a}) (P : Ideal R) [P.IsPrime] :
    ∃ u : R, u ∉ P ∧ ∃ x ∈ J, algebraMap R (Localization.Away u) x ∈ (Localization.Away u)⁰ ∧
      J.map (algebraMap R (Localization.Away u)) =
        Ideal.span {algebraMap R (Localization.Away u) x} := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    rw [pow_succ'] at h
    have hnot : ¬ J * J ^ n ≤ Ideal.span {a} * P := by
      intro le
      obtain ⟨z,hz,he⟩ := Ideal.mem_span_singleton_mul.mp
        (le (show a ∈ J * J ^ n by rw [h]; exact Ideal.subset_span (Set.mem_singleton a)))
      have hz1 : z = 1 := (isRegular_iff_mem_nonZeroDivisors.mpr ha).1 (he.trans (mul_one a).symm)
      exact (show P.IsPrime from inferInstance).ne_top (Ideal.eq_top_iff_one P |>.mpr (hz1 ▸ hz))
    rw [Ideal.mul_le] at hnot
    push Not at hnot
    obtain ⟨x,hx,y,hy,hxy⟩ := hnot
    have dvd (z : R) (hz : z ∈ J) : a ∣ z * y :=
      Ideal.mem_span_singleton.mp (h ▸ Ideal.mul_mem_mul hz hy)
    obtain ⟨u,hu⟩ := dvd x hx
    refine ⟨u,fun hp => hxy (Ideal.mem_span_singleton_mul.mpr ⟨u,hp,hu.symm⟩),x,hx,?_⟩
    let f := algebraMap R (Localization.Away u)
    have unit : IsUnit (f u) := IsLocalization.Away.algebraMap_isUnit u
    have ha' : f a ∈ (Localization.Away u)⁰ :=
      IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers u) (Localization.Away u) ha
    have hu' : f x * f y = f a * f u := by rw [← map_mul,hu,map_mul]
    have reg : f x ∈ (Localization.Away u)⁰ ∧ f y ∈ (Localization.Away u)⁰ :=
      mul_mem_nonZeroDivisors.mp (hu'.symm ▸ mul_mem_nonZeroDivisors.mpr
        ⟨ha',unit.mem_nonZeroDivisors⟩)
    refine ⟨reg.1,le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem f hx)))⟩
    intro z hz
    obtain ⟨t,ht⟩ := dvd z hz
    obtain ⟨v,hv⟩ := unit.exists_right_inv
    change f z ∈ Ideal.span {f x}
    apply Ideal.mem_span_singleton.mpr
    refine ⟨v*f t,(isRegular_iff_mem_nonZeroDivisors.mpr reg.2).2 ?_⟩
    calc
      f z * f y = f a * f t := by rw [← map_mul,ht,map_mul]
      _ = f a * (f u*v) * f t := by rw [hv,mul_one]
      _ = f x * (v*f t) * f y := by rw [← mul_assoc,← hu']; ring
end Q473Plus.Effect.Payload
