import Mathlib

namespace Q473Plus.Lie.Primes

open Matrix

/-- A finite list of Rosati Gram tables bounds the absolute regular
trace discriminant, independently of the involution matrix. -/
theorem regularTrace_bound_of_rosati_tables_d06
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (tables : Finset (Matrix ι ι ℤ))
    (regularTrace involution : Matrix ι ι ℤ)
    (twice : involution * involution = 1)
    (listed : involution.transpose * regularTrace ∈ tables) :
    regularTrace.det.natAbs ≤ tables.sup (fun G => G.det.natAbs) := by
  have h : involution.det.natAbs * involution.det.natAbs = 1 := by
    rw [← Int.natAbs_mul, ← Matrix.det_mul, twice, Matrix.det_one]
    rfl
  have unit : involution.det.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h
  have bound := Finset.le_sup (f := fun G : Matrix ι ι ℤ => G.det.natAbs) listed
  simpa only [Matrix.det_mul, Matrix.det_transpose, Int.natAbs_mul, unit,
    one_mul] using bound

end Q473Plus.Lie.Primes
