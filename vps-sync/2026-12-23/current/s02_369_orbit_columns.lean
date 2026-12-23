import Mathlib

namespace Q473.OrbitColumns369

theorem select_columns {ℓ : ℕ} [Fact ℓ.Prime] {I α : Type*}
    [Fintype I] [DecidableEq I] (v : α → I → ℚ_[ℓ])
    (hv : Submodule.span ℚ_[ℓ] (Set.range v) = ⊤) :
    ∃ f : I → α, (Matrix.of fun i j => v (f j) i).det ≠ 0 := by
  classical
  obtain ⟨κ, a, _, hspan, hli⟩ := exists_linearIndependent' ℚ_[ℓ] v
  let b : Module.Basis κ ℚ_[ℓ] (I → ℚ_[ℓ]) :=
    Module.Basis.mk hli (hspan.trans hv).ge
  letI : Fintype κ := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  have hc : Fintype.card I = Fintype.card κ :=
    (Module.finrank_eq_card_basis (Pi.basisFun ℚ_[ℓ] I)).symm.trans
      (Module.finrank_eq_card_basis b)
  let e := Fintype.equivOfCardEq hc
  let A : Matrix I I ℚ_[ℓ] := Matrix.of fun i j => v (a (e j)) i
  have hi : LinearIndependent ℚ_[ℓ] A.col := hli.comp e e.injective
  have hu : IsUnit A := Matrix.linearIndependent_col_iff_isUnit.mp hi
  exact ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero⟩

end Q473.OrbitColumns369
