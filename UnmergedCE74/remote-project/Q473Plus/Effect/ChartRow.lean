import Q473Plus.Effect.ChartFormula
import Q473Plus.Effect.ChartDegreeRelations
import Q473Plus.Effect.ConeQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {a p r d : ℕ}

theorem chart_row (c : R → k) (one : R) (mon : Fin a → Formula R (Fin r))
    (slot : Fin a → Fin a → Fin p) (x : Fin p → Ω)
    (L : (Fin a → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω d))
    (basis : ∀ i, MvPolynomial.rename (fun j => ((0 : Fin 1), j))
      ((mon i).poly (algebraMap k Ω ∘ c)) = (L (Pi.single i 1)).val) :
    ∀ i, Pi.single i 1 - (fun j => x (slot i j)) ∈
      degreeRelations L (coneIdeal c (chartFormula one mon slot) x) := by
  intro i
  let F := (homogeneousSubmodule (Fin 1 × Fin r) Ω d).subtype.comp L.toLinearMap
  have h : ∑ j, x (slot i j) • (Pi.single j 1 : Fin a → Ω) =
      (fun j => x (slot i j)) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change F (Pi.single i 1 - (fun j => x (slot i j))) ∈
    coneIdeal c (chartFormula one mon slot) x
  rw [← h, map_sub, map_sum]
  simp only [map_smul]
  have e : (chartFormula one mon slot i).poly (familyCoeff c x) =
      F (Pi.single i 1) - ∑ j, x (slot i j) • F (Pi.single j 1) := by
    simp only [chartFormula_poly, basis] <;> rfl
  rw [← e]
  exact Ideal.le_radical (Ideal.subset_span ⟨i,rfl⟩)

end Q473Plus.Effect.Atlas.Query

