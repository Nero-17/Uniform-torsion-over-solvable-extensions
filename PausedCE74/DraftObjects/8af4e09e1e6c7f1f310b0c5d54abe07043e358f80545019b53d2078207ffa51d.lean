import Legendre473AddEval

namespace Q473.Legendre473
open MvPolynomial

theorem kummer_infinity_equation :
    y true ^ 2 = x true * (1 - x true) * (1 - 3 * x true) := by
  have he := chart_equation true
  unfold x y
  simp [equation] at he
  first | exact he | linear_combination he | linear_combination -he

private theorem infinity_one_sub_unit {R : Type*} [CommRing R] [IsLocalRing R]
    (a : R) (ha : a ∈ IsLocalRing.maximalIdeal R) : IsUnit (1 - a) := by
  by_contra h
  have hb : 1 - a ∈ IsLocalRing.maximalIdeal R := h
  have hc := (IsLocalRing.maximalIdeal R).add_mem hb ha
  rw [sub_add_cancel] at hc
  exact (IsLocalRing.maximalIdeal R).isMaximal.ne_top (Ideal.eq_top_iff_one.mpr hc)

theorem kummer_infinity_local {R : Type*} [CommRing R] [IsLocalRing R]
    (f : Chart true →+* R) (hu : f (x true) ∈ IsLocalRing.maximalIdeal R) :
    IsUnit ((1 - f (x true)) * (1 - 3 * f (x true))) ∧
    (∃ e : Rˣ, f (x true) = f (y true) ^ 2 * (e : R)) ∧
    Ideal.span ({f (x true)} : Set R) =
      Ideal.span ({f (y true)} : Set R) ^ 2 := by
  have h₁ := infinity_one_sub_unit _ hu
  have h₃ := infinity_one_sub_unit _ ((IsLocalRing.maximalIdeal R).mul_mem_left 3 hu)
  refine ⟨h₁.mul h₃, ?_⟩
  obtain ⟨e, he⟩ := h₁.mul h₃
  have h : f (y true) ^ 2 = f (x true) * (e : R) := by
    rw [he, ← mul_assoc]
    simpa only [map_pow, map_mul, map_sub, map_one, map_ofNat] using
      congrArg (fun a : Chart true => f a) kummer_infinity_equation
  have hi : f (x true) = f (y true) ^ 2 * (↑(e⁻¹) : R) := by
    rw [h, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨⟨e⁻¹, hi⟩, ?_⟩
  rw [Ideal.span_singleton_pow]
  exact le_antisymm (Ideal.span_singleton_le_span_singleton.mpr ⟨_, hi⟩)
    (Ideal.span_singleton_le_span_singleton.mpr ⟨_, h⟩)

end Q473.Legendre473