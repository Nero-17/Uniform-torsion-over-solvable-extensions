import Q473Plus.Effect.WordFormula

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k : Type} [Field k] {r : ℕ}

def chartPowerProduct (one : R) (v : Fin r → ℕ) : Formula R (Fin r) :=
  formulaProd one fun i => formulaPower one (.var i) (v i)

theorem chartPowerProduct_poly (c : R → k) (one : R) (hc : c one = 1) (v : Fin r → ℕ) :
    (chartPowerProduct one v).poly c = ∏ i, MvPolynomial.X i ^ v i := by
  rw [chartPowerProduct, prod_poly c one hc]
  apply Finset.prod_congr rfl
  intro i _
  induction v i with
  | zero => simp [formulaPower, Formula.poly, hc]
  | succ n ih => rw [formulaPower, Formula.poly, ih, pow_succ] <;> rfl

end Q473Plus.Effect.Atlas.Query

