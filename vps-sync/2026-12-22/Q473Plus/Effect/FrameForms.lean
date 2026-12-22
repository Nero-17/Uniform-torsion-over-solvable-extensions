import Mathlib

open Module

namespace Q473Plus

/-- Independent linear forms of full cardinality give the prescribed coordinates. -/
theorem frameForms {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {r : ℕ} (forms : Fin r → Module.Dual k W)
    (hind : LinearIndependent k forms) (hdim : finrank k W = r) :
    ∃ f : W ≃ₗ[k] (Fin r → k), ∀ w i, f w i = forms i w := by
  classical
  by_cases hr : r = 0
  · have hzero : finrank k W = 0 := hdim.trans hr
    exact ⟨LinearEquiv.ofFinrankEq _ _ (by simp [hzero, hr]), fun _ i => Fin.elim0 (Fin.cast hr i)⟩
  letI : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
  have hc : Fintype.card (Fin r) = finrank k (Module.Dual k W) := by
    simp [hdim]
  let b := basisOfLinearIndependentOfCardEqFinrank hind hc
  refine ⟨(Module.evalEquiv k W).trans b.dualBasis.equivFun, ?_⟩
  intro w i
  change b.dualBasis.repr (Module.evalEquiv k W w) i = forms i w
  rw [Basis.dualBasis_repr]
  change (b i) w = forms i w
  simp [b]

end Q473Plus



