import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Localization.NormTrace

open NumberField
open scoped nonZeroDivisors

namespace Q473.CE74.R907

theorem trace_cast {K : Type*} [Field K] [NumberField K]
    (p : PowerBasis ℚ K) (hp : IsIntegral ℤ p.gen) :
    let a : 𝓞 K := ⟨p.gen, hp⟩
    algebraMap ℤ ℚ (Algebra.discr ℤ (fun i : Fin p.dim => a ^ (i : ℕ))) =
      (Algebra.traceMatrix ℚ p.basis).det := by
  intro a
  have he (i : Fin p.dim) :
      p.basis i = algebraMap (𝓞 K) K (a ^ (i : ℕ)) := by
    rw [p.basis_eq_pow, map_pow]
    rfl
  unfold Algebra.discr
  rw [RingHom.map_det]
  congr 1
  ext i j : 2
  change algebraMap ℤ ℚ (Algebra.trace ℤ (𝓞 K) (a ^ (i : ℕ) * a ^ (j : ℕ))) =
    Algebra.trace ℚ K (p.basis i * p.basis j)
  rw [he i, he j, ← map_mul]
  exact (Algebra.trace_localization ℤ ℤ⁰ _).symm

end Q473.CE74.R907
