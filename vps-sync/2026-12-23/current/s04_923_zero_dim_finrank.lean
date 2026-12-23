import Mathlib

namespace Q473.CE74.PointBound923

theorem finiteDimensional_quotient_of_krullDimLE_zero
    {K σ : Type*} [Field K] [Finite σ] (J : Ideal (MvPolynomial σ K))
    (h : Ring.KrullDimLE 0 (MvPolynomial σ K ⧸ J)) :
    FiniteDimensional K (MvPolynomial σ K ⧸ J) := by
  classical
  letI := Fintype.ofFinite σ
  exact (Module.finite_iff_krullDimLE_zero K (MvPolynomial σ K ⧸ J)).mpr h

end Q473.CE74.PointBound923
