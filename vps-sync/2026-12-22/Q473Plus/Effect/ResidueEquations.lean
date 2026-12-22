import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Eval

namespace Q473Plus.Effect.Degree
open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [CharZero K] {ι : Type}

theorem residue_zero_iff (a : L) (p : ι → Polynomial K) (F : MvPolynomial ι K) :
    (MvPolynomial.aeval p F) %ₘ (minpoly K a) = 0 ↔
      MvPolynomial.aeval (fun i => Polynomial.aeval a (p i)) F = 0 := by
  have comp : (Polynomial.aeval a).comp (MvPolynomial.aeval p) =
      MvPolynomial.aeval (fun i => Polynomial.aeval a (p i)) := by
    ext i
    simp
  rw [Polynomial.modByMonic_eq_zero_iff_dvd
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) a)), ← comp,
    AlgHom.comp_apply]
  constructor
  · rintro ⟨q,hq⟩
    rw [hq,map_mul,minpoly.aeval,zero_mul]
  · exact minpoly.dvd K a

end Q473Plus.Effect.Degree

