import Mathlib

namespace Q473Plus.Lie.Nearby

theorem factorMinor67 {R I J K L : Type*} [CommRing R]
    (X : Matrix I J R) (rows : K → I) (cols : L → J)
    (a b : K) (c d : L)
    (h : X.submatrix rows cols a c * X.submatrix rows cols b d -
      X.submatrix rows cols a d * X.submatrix rows cols b c ≠ 0) :
    rows a ≠ rows b ∧ cols c ≠ cols d ∧
    X (rows a) (cols c) * X (rows b) (cols d) -
      X (rows a) (cols d) * X (rows b) (cols c) ≠ 0 := by
  change X (rows a) (cols c) * X (rows b) (cols d) -
    X (rows a) (cols d) * X (rows b) (cols c) ≠ 0 at h
  refine ⟨?_, ?_, h⟩
  · intro eq
    apply h
    rw [eq, mul_comm, sub_self]
  · intro eq
    apply h
    rw [eq, sub_self]

theorem factorCopyMinor67 {R I : Type*} [CommRing R] [IsDomain R]
    (X : Matrix I I R) (a b c d : I)
    (same : X b d = X a c) (cross : X a d = 0) (nz : X a c ≠ 0) :
    a ≠ b ∧ c ≠ d ∧ X a c * X b d - X a d * X b c ≠ 0 := by
  apply factorMinor67 X id id a b c d
  change X a c * X b d - X a d * X b c ≠ 0
  rw [same, cross, zero_mul, sub_zero]
  exact mul_ne_zero nz nz

end Q473Plus.Lie.Nearby
