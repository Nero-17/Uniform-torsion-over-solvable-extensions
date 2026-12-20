import ExactJoinTerminal19JInvariant

namespace Q473Plus.Lie

local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem legendre473_curve_j_not_integral : ¬ IsIntegral ℤ terminal19Curve.j := by
  intro h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact terminal19_curve_j_not_integer ⟨z, by simpa using hz⟩

theorem legendre473_curve_j_not_integral_map {K : Type*} [Field K] [Algebra ℚ K]
    [CharZero K] : ¬ IsIntegral ℤ (algebraMap ℚ K terminal19Curve.j) := by
  intro h
  apply legendre473_curve_j_not_integral
  obtain ⟨p, hp, he⟩ := h
  refine ⟨p, hp, (algebraMap ℚ K).injective ?_⟩
  change algebraMap ℚ K (Polynomial.aeval terminal19Curve.j p) = algebraMap ℚ K 0
  rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
  exact he

end Q473Plus.Lie


