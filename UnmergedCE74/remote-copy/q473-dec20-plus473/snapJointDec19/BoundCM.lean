import ExactJoinTerminal19JInvariant

namespace Q473Plus.Lie

local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem terminal19_curve_j_not_integral : ¬ IsIntegral ℤ terminal19Curve.j := by
  intro h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact terminal19_curve_j_not_integer ⟨z, by simpa using hz⟩

theorem terminal19_curve_not_cm {CM : Prop}
    (cm_integral : CM → IsIntegral ℤ terminal19Curve.j) : ¬ CM :=
  fun h => terminal19_curve_j_not_integral (cm_integral h)

end Q473Plus.Lie
