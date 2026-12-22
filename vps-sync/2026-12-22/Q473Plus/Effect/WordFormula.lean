import Q473Plus.Effect.HyperplaneQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d r b p : ℕ}

def wordFormula (one : R) (slots : (Fin d → Fin r) → Fin b) :
    Formula (R ⊕ (Fin b ⊕ Fin p)) (Fin r) :=
  matrixSum (.inl one) fun j : Fin (r ^ d) =>
    .mul (.coeff (.inr (.inl (slots (finFunctionFinEquiv.symm j)))))
      (formulaProd (.inl one) fun i : Fin d => .var (finFunctionFinEquiv.symm j i))

theorem wordFormula_poly (c : R → k) (one : R) (hc : c one = 1)
    (slots : (Fin d → Fin r) → Fin b) (u : Fin b → Ω) (x : Fin p → Ω) :
    (wordFormula (p := p) one slots).poly (familyCoeff c (Sum.elim u x)) =
      ∑ w : Fin d → Fin r, C (u (slots w)) * ∏ i, X (w i) := by
  have h : familyCoeff c (Sum.elim u x) (.inl one) = 1 := by
    simp [familyCoeff, Function.comp_def, hc]
  rw [wordFormula, matrixSum_poly]
  simp only [Formula.poly, prod_poly _ _ h]
  exact (finFunctionFinEquiv : (Fin d → Fin r) ≃ Fin (r ^ d)).symm.sum_comp
    (fun w => C (u (slots w)) * ∏ i, X (w i))

end Q473Plus.Effect.Atlas.Query

