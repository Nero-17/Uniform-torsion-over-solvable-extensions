import Q473Plus.Effect.ChartMonomialBasis
import Q473Plus.Effect.ChartMonomialFormula
import Q473Plus.Effect.ChartMonomialRename
import Q473Plus.Effect.ChartExpEnum
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def chartStandard (one : R) (r d : ℕ) (i : Fin (chartCount r d)) : Formula R (Fin r) :=
  chartPowerProduct one (fun j => ((chartExpEnum r d i).val (0,j)).val)

theorem chart_standard_basis (c : R → k) (one : R) (hc : c one = 1) (r d : ℕ) :
    ∃ L : (Fin (chartCount r d) → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω d),
      ∀ i, MvPolynomial.rename (fun j => ((0 : Fin 1), j))
        ((chartStandard one r d i).poly (algebraMap k Ω ∘ c)) = (L (Pi.single i 1)).val := by
  let e := (chartExpEnum r d).trans (chartExpMap r d)
  obtain ⟨L,hL⟩ := chart_monomial_basis (K := Ω) e
  refine ⟨L,fun i => ?_⟩
  rw [hL,chartStandard,chartPowerProduct_poly (algebraMap k Ω ∘ c) one (by simp [hc])]
  exact chart_monomial_rename (e i).val
end Q473Plus.Effect.Atlas.Query

