import Mathlib
open Module
namespace Q473Plus.Cad
theorem volumeGermCokernelBound
    {A B Q H D : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (principal : A →ₗ[ℂ] B)
    (first : (B ⧸ LinearMap.range principal) →ₗ[ℂ] Q)
    (second : LinearMap.ker first →ₗ[ℂ] H)
    (third : LinearMap.ker second →ₗ[ℂ] D) (inj : Function.Injective third) :
    finrank ℂ (B ⧸ LinearMap.range principal) ≤
      finrank ℂ Q + finrank ℂ H + finrank ℂ D := by
  have h₁ := first.finrank_range_add_finrank_ker
  have h₂ := second.finrank_range_add_finrank_ker
  have hq := (LinearMap.range first).finrank_le
  have hh := (LinearMap.range second).finrank_le
  have hd := LinearMap.finrank_le_finrank_of_injective inj
  omega
end Q473Plus.Cad
