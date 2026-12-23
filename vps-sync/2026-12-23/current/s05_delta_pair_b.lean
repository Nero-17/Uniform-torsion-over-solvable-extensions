import Mathlib

open Matrix Module

namespace Q473.CE74.DeltaPairB

variable {ι M : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup M]

/-- In parent coordinates D is the trace pairing, S the integral star
automorphism, and C the columns of a full-rank sublattice basis.
The star acts on the second argument of the pairing. -/
theorem star_trace_det (b : Basis ι ℤ M) (N : Submodule ℤ M)
    (c : Basis ι ℤ N) (D : Matrix ι ι ℤ) (S : (Matrix ι ι ℤ)ˣ) :
    let C := b.toMatrix (N.subtype ∘ c)
    |(Cᵀ * D * ((S : Matrix ι ι ℤ) * C)).det| =
      |D.det| * (Nat.card (M ⧸ N) : ℤ) ^ 2 := by
  dsimp only
  letI : Module.Free ℤ M := Module.Free.of_basis b
  letI : Module.Finite ℤ M := Module.Finite.of_basis b
  have hi := Submodule.natAbs_det_basis_change b N c
  change (b.det (N.subtype ∘ c)).natAbs = _ at hi
  rw [Basis.det_apply] at hi
  have hu : IsUnit (S : Matrix ι ι ℤ).det :=
    S.isUnit.map (Matrix.detMonoidHom)
  have hs : |(S : Matrix ι ι ℤ).det| = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    abs_mul, abs_mul, abs_mul, hs, ← hi, Int.natCast_natAbs]
  ring

end Q473.CE74.DeltaPairB
