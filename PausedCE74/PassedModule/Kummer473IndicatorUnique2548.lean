import Kummer473IndicatorGlue2548

namespace Q473.Kummer473
variable {R : Type} [CommRing R]

private theorem indicatorZero2548 (x : R) (hx : x*x = x)
    (hall : ∀ P : Ideal R, P.IsPrime → x ∈ P) : x = 0 := by
  by_contra hn
  have hp : Ideal.span ({1-x} : Set R) ≠ ⊤ := by
    intro ht
    have h1 : (1 : R) ∈ Ideal.span ({1-x} : Set R) := by
      rw [ht]
      exact Submodule.mem_top
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp h1
    apply hn
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * ((1-x)*a) := congrArg (x * ·) ha
      _ = 0 := by rw [← mul_assoc, mul_sub, mul_one, hx, sub_self, zero_mul]
  obtain ⟨P,hmax,hle⟩ := Ideal.exists_le_maximal _ hp
  have hs : 1-x ∈ P := hle (Ideal.subset_span (Set.mem_singleton _))
  have h1 := P.add_mem hs (hall P hmax.isPrime)
  rw [sub_add_cancel] at h1
  apply hmax.isPrime.ne_top
  apply top_unique
  intro y _
  simpa only [mul_one] using P.mul_mem_left y h1

theorem indicatorUnique2548 (e f : R) (he : e*e = e) (hf : f*f = f)
    (h : ∀ P : Ideal R, P.IsPrime → (e ∈ P ↔ f ∈ P)) : e = f := by
  have aux (a b : R) (ha : a*a = a) (hb : b*b = b)
      (hab : ∀ P : Ideal R, P.IsPrime → (a ∈ P ↔ b ∈ P)) : a = a*b := by
    have hc : (1-b)*(1-b) = 1-b := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hb, sub_self, sub_zero]
    have hz : a*(1-b) = 0 := by
      apply indicatorZero2548
      · rw [mul_mul_mul_comm,ha,hc]
      intro P hP
      have hm : b*(1-b) ∈ P := by
        rw [mul_sub,mul_one,hb,sub_self]
        exact P.zero_mem
      rcases hP.mem_or_mem hm with h1 | h2
      · rw [mul_comm]
        exact P.mul_mem_left _ ((hab P hP).mpr h1)
      · exact P.mul_mem_left _ h2
    rw [mul_sub,mul_one] at hz
    exact sub_eq_zero.mp hz
  exact (aux e f he hf h).trans ((mul_comm e f).trans
    (aux f e hf he (fun P hP => (h P hP).symm)).symm)

end Q473.Kummer473
