import HilbertPivotInjective
import HilbertPivotChange
namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory AlgebraicGeometry
theorem chartPoint_iff {K L : Type} [Field K] [Field L] [Algebra K L]
    {m : ℕ} {P : Scheme.{0}} (j : Fin m)
    (chart : Spec (.of (MvPolynomial {i : Fin m // i ≠ j} K)) ⟶ P) [Mono chart]
    (v x : Fin m → L) (hv : v j ≠ 0) (hx : x j ≠ 0) :
    pivotPoint K j v ≫ chart = pivotPoint K j x ≫ chart ↔
      ∀ i k, v i * x k = x i * v k := by
  rw [cancel_mono]
  exact ⟨pivotPoint_minor hv hx, fun h => pivotPoint_of_minor j v x hv hx (fun i => h i j)⟩
end Q473Plus.Effect.Payload.HilbertParameterCode

