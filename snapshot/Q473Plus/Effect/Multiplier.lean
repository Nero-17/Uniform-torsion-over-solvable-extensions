import Q473Plus.Effect.ExponentCode
import Q473Plus.Effect.FormulaTerm
namespace Q473Plus.Effect.Atlas
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n d : ℕ}

def multiplier (one : R) (d : ℕ) (j : Fin ((d+1)^n) → I) (v : Fin n → I) : Formula R I :=
  matrixSum one fun a => .mul (.var (j a)) (formulaProd one fun i =>
    formulaPower one (.var (v i)) (exponentTuple n d a i))

noncomputable def coefficientPolynomial (n d : ℕ) (u : Fin ((d+1)^n) → Ω) :=
  ∑ i, monomial (exponentVector n d i) (u i)

theorem multiplier_eval (c : R → k) (one : R) (hc : c one = 1) (x : I → Ω)
    (j : Fin ((d+1)^n) → I) (v : Fin n → I) :
    aeval x ((multiplier one d j v).poly c) = eval (x ∘ v) (coefficientPolynomial n d (x ∘ j)) := by
  rw [multiplier,matrixSum_spec,coefficientPolynomial,map_sum]
  exact Finset.sum_congr rfl fun i _ => formulaTerm_eval c one hc x (j i) v (exponentVector n d i)

theorem multiplier_complete (p : MvPolynomial (Fin n) Ω) (h : p.totalDegree ≤ d) :
    ∃ u, coefficientPolynomial n d u = p :=
  ⟨fun i => p.coeff (exponentVector n d i),(bounded_expansion p h).symm⟩
end Q473Plus.Effect.Atlas
