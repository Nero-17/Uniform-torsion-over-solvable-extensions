import Mathlib

namespace Q473.DualIndex754

variable (n : Type*) [DecidableEq n] [Fintype n]
variable (K : Type*) [CommRing K]

noncomputable def dual : Matrix.GeneralLinearGroup n K ≃* Matrix.GeneralLinearGroup n K :=
  (MulEquiv.inv' (Matrix.GeneralLinearGroup n K)).trans
    (Matrix.GeneralLinearGroup.transposeMulEquiv n (R := K)).symm

variable {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]

noncomputable def dualPi :
    (∀ i, Matrix.GeneralLinearGroup n (R i)) ≃* (∀ i, Matrix.GeneralLinearGroup n (R i)) :=
  MulEquiv.piCongrRight (fun i => dual n (R i))

theorem dualPi_apply (x : ∀ i, Matrix.GeneralLinearGroup n (R i)) (i : ι) :
    (dualPi n R x i : Matrix n n (R i)) =
      Matrix.transpose ((x i)⁻¹ : Matrix.GeneralLinearGroup n (R i)).val := by
  rfl

theorem dual_index (H A : Subgroup (∀ i, Matrix.GeneralLinearGroup n (R i))) :
    (H.map (dualPi n R).toMonoidHom).relIndex (A.map (dualPi n R).toMonoidHom) =
      H.relIndex A :=
  Subgroup.relIndex_map_map_of_injective H A (dualPi n R).injective

#print axioms dualPi_apply
#print axioms dual_index
end Q473.DualIndex754
