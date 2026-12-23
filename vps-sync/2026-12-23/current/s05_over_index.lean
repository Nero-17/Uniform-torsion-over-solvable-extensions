import Mathlib

namespace Q473Plus.Over1506

open Module

theorem quotient_card_eq_coordinate_det {E ι : Type*} [AddCommGroup E]
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ E)
    (v : ι → E) (hv : LinearIndependent ℤ v) :
    Nat.card (E ⧸ Submodule.span ℤ (Set.range v)) = (b.toMatrix v).det.natAbs := by
  letI : Module.Free ℤ E := Module.Free.of_basis b
  letI : Module.Finite ℤ E := Module.Finite.of_basis b
  have h : (fun i => ((Basis.span hv i : Submodule.span ℤ (Set.range v)) : E)) = v := by
    funext i
    simp [Basis.span_apply]
  rw [← Submodule.natAbs_det_basis_change b _ (Basis.span hv)]
  change (b.det (fun i => ((Basis.span hv i : Submodule.span ℤ (Set.range v)) : E))).natAbs = _
  rw [h, Basis.det_apply]

end Q473Plus.Over1506
