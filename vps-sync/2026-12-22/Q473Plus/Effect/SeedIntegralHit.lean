import Q473Plus.Effect.SeedIntegral
import Q473Plus.Effect.Integral
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Polynomial
variable (K : Type) [Field K] [NumberField K]
theorem seedIntegral_hit (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] :
    ∃ (p : K[X]) (P : ℤ[X]), 0 < p.natDegree ∧ seedPrimeTest P = true ∧
      p ∣ P.map (algebraMap ℤ K) ∧ P.natDegree = Module.finrank ℚ K * p.natDegree ∧
      Nonempty (AdjoinRoot p ≃ₐ[K] L) := by
  obtain ⟨x,hint,hx⟩ := Q473.integral_primitive_element L
  exact seedIntegral_of_generator K L x hint hx
#print axioms seedIntegral_hit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
