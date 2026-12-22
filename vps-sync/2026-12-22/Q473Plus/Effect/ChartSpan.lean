import Q473Plus.Effect.ChartGeneratedMove
import Q473Plus.Effect.ChartFormula
import Q473Plus.Effect.ChartTruncate
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {a p r d q : ℕ}

theorem chart_span (c : R → k) (one : R) (mon : Fin a → Formula R (Fin r))
    (slot : Fin a → Fin a → Fin p) (x : Fin p → Ω)
    (L : (Fin a → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω d))
    (basis : ∀ i, MvPolynomial.rename (fun j => ((0 : Fin 1), j))
      ((mon i).poly (algebraMap k Ω ∘ c)) = (L (Pi.single i 1)).val)
    (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (code : (Fin q → Fin a) → ℕ)
    (hv : chartNormal code (degreeRelations L P) (fun i j => x (slot i j))) :
    Ideal.span (Set.range fun i => (chartFormula one mon slot i).poly (familyCoeff c x)) =
      degreeSpan P d := by
  simp only [chartFormula_poly, basis]
  exact (chart_truncate L P code _ hv).symm

end Q473Plus.Effect.Atlas.Query

