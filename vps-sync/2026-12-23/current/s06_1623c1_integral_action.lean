import Mathlib

namespace Q473.Period1623

theorem integral_action (R H : Type*) [Ring R] [AddCommGroup H]
    [Module R H] [Module.Free ℤ H] [Module.Finite ℤ H] :
    ∃ (b : Module.Basis (Fin (Module.finrank ℤ H)) ℤ H)
      (ρ : R →+* Matrix (Fin (Module.finrank ℤ H)) (Fin (Module.finrank ℤ H)) ℤ),
      ∀ r x, (ρ r).mulVec (b.repr x) = b.repr (r • x) := by
  classical
  let b := Module.finBasis ℤ H
  let a : R → Module.End ℤ H := fun r =>
    AddMonoidHom.toIntLinearMap
      ({ toFun := fun x : H => r • x
         map_zero' := smul_zero r
         map_add' := fun x y => smul_add r x y } : H →+ H)
  let f : R →+* Module.End ℤ H :=
    { toFun := a
      map_zero' := by ext x; exact zero_smul R x
      map_one' := by ext x; exact one_smul R x
      map_add' := by intro r s; ext x; exact add_smul r s x
      map_mul' := by intro r s; ext x; exact mul_smul r s x }
  refine ⟨b, (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp f, ?_⟩
  intro r x
  exact LinearMap.toMatrix_mulVec_repr b b (a r) x

end Q473.Period1623
