import Mathlib

namespace Q473.GramTransport2276

open Matrix

variable {O K ι J : Type*} [CommRing O] [Field K] [Algebra O K]
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

def B (A : ι → Matrix J J O) (U W : Matrix J J K) (i : ι) : Matrix J J K :=
  U * (A i).map (algebraMap O K) * W

theorem gram_transport (A : ι → Matrix J J O) (U W : Matrix J J K)
    (inv : W * U = 1) :
    (Matrix.of fun i j => Matrix.trace (B A U W i * B A U W j)).det =
      algebraMap O K (Matrix.of fun i j => Matrix.trace (A i * A j)).det := by
  have cancel (X Y : Matrix J J K) :
      (U * X * W) * (U * Y * W) = U * (X * Y) * W := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (U * X) W U, inv, mul_one, mul_assoc U X Y]
  rw [RingHom.map_det]
  congr 1
  ext i j : 2
  change Matrix.trace (B A U W i * B A U W j) =
    algebraMap O K (Matrix.trace (A i * A j))
  unfold B
  rw [cancel, Matrix.trace_mul_comm, ← mul_assoc, inv, one_mul]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

end Q473.GramTransport2276
#print axioms Q473.GramTransport2276.gram_transport
