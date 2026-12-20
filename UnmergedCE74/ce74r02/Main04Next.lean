import ExactStableActual
import ExactJoinLie21Complete

namespace Q473Plus.Exact
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473.Variety Q473.Fields

/-- A fixed-vector test on the actual rational representation, evaluated
directly on the fixing subgroup of the same solvable layer. -/
theorem actual_closed_layer_fixed_iff {g d : ℕ} (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] (i : Member g d) (h : ℕ)
    (v : Fin (2 * g) → ℚ_[p]) :
    (∀ x ∈ closure (Subgroup.derivedSeries (actualImage analytic p i) h :
        Set (actualImage analytic p i)), rationalAction (actualImage analytic p i) x v = v) ↔
      ∀ σ ∈ ((solvableLayer i.K h).fixingSubgroup :
        Set (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)),
        rationalAction (actualImage analytic p i)
          ((LayerCoordinates.representation (Gal i.K)
            (actualCoordinates analytic p i)).rangeRestrict σ) v = v := by
  rw [← actual_closed_derived_image analytic p i h]
  constructor
  · intro fixed σ hσ
    exact fixed _ ⟨σ, hσ, rfl⟩
  · rintro fixed x ⟨σ, hσ, rfl⟩
    exact fixed σ hσ

end Q473Plus.Exact
