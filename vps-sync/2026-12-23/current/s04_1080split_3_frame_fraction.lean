import Mathlib

namespace Q473.FrameFraction1080

variable {R : Type*} [CommRing R] [IsDomain R]
  {M : Type*} [AddCommGroup M] [Module R M]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

def coeff (b : Module.Basis Unit R M) (x : M) : K :=
  algebraMap R K (b.repr x ())

theorem coeff_injective (b : Module.Basis Unit R M) :
    Function.Injective (coeff K b) := by
  intro x y h
  unfold coeff at h
  have hxy := (IsFractionRing.injective R K) h
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  cases i
  exact hxy

end Q473.FrameFraction1080
