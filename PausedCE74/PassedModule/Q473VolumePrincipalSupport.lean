import Q473VolumeGermUpper
open Module
namespace Q473Plus.Cad
theorem volumePrincipalSupportUpper {V W H Z : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    (t : V →ₗ[ℂ] W) (onto : Function.Surjective t) (d : ℕ)
    (principal : LinearMap.ker t →ₗ[ℂ] (Fin d → H))
    (restrict : LinearMap.ker t →ₗ[ℂ] Z)
    (sep : ∀ a, principal a = 0 → restrict a = 0 → a = 0) :
    (finrank ℂ V : ℝ) - (finrank ℂ W : ℝ) ≤
      (d : ℝ) * finrank ℂ H + finrank ℂ Z := by
  refine volumeGermUpperOfKernel t onto d principal
    (restrict.comp (LinearMap.ker principal).subtype) ?_
  intro a b h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply sep
  · rw [map_sub, LinearMap.mem_ker.mp a.property, LinearMap.mem_ker.mp b.property, sub_self]
  · rw [map_sub, sub_eq_zero]
    exact h
end Q473Plus.Cad
