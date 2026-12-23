import Mathlib
import s04_979_polynomial_witness

namespace Q473Plus.Effect.Search979.Witness
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable (b : PowerBasis K L) {m : ℕ}

def packPolynomial (p : MvPolynomial (Fin m) L) : Sparse K b.dim m :=
  p.support.toList.map fun v =>
    (Finsupp.equivFunOnFinite v, b.basis.equivFun (p.coeff v))

def interpretPolynomial (s : Sparse K b.dim m) : MvPolynomial (Fin m) L :=
  (s.map fun t => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.1)
    (b.basis.equivFun.symm t.2)).sum

theorem interpret_packPolynomial (p : MvPolynomial (Fin m) L) :
    interpretPolynomial b (packPolynomial b p) = p := by
  unfold interpretPolynomial packPolynomial
  rw [List.map_map, Finset.sum_map_toList]
  change (∑ v ∈ p.support, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite v)) (b.basis.equivFun.symm (b.basis.equivFun (p.coeff v)))) = p
  simp only [Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact MvPolynomial.support_sum_monomial_coeff p

def packFraction (q : MvPolynomial (Fin m) L × MvPolynomial (Fin m) L) :
    FractionData K b.dim m :=
  (packPolynomial b q.1, packPolynomial b q.2)

def interpretFraction (s : FractionData K b.dim m) :
    MvPolynomial (Fin m) L × MvPolynomial (Fin m) L :=
  (interpretPolynomial b s.1, interpretPolynomial b s.2)

theorem interpret_packFraction (q : MvPolynomial (Fin m) L × MvPolynomial (Fin m) L) :
    interpretFraction b (packFraction b q) = q := by
  simp only [interpretFraction, packFraction, interpret_packPolynomial, Prod.mk.eta]

#print axioms interpret_packPolynomial
#print axioms interpret_packFraction
end
end Q473Plus.Effect.Search979.Witness
