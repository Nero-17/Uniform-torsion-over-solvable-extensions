import Main04Next

namespace Q473Plus.Exact
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473.Variety Q473.Fields

/-- Fixed vectors in the actual coordinates persist up the solvable tower.
The same representation is used at both depths. -/
theorem actual_layer_fixed_persists {g d : ℕ} (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] (i : Member g d) {h k : ℕ} (hk : h ≤ k)
    (v : Fin (2 * g) → ℚ_[p])
    (fixed : ∀ σ ∈ ((solvableLayer i.K h).fixingSubgroup :
        Set (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)),
        rationalAction (actualImage analytic p i)
          ((LayerCoordinates.representation (Gal i.K)
            (actualCoordinates analytic p i)).rangeRestrict σ) v = v) :
    ∀ σ ∈ ((solvableLayer i.K k).fixingSubgroup :
        Set (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)),
        rationalAction (actualImage analytic p i)
          ((LayerCoordinates.representation (Gal i.K)
            (actualCoordinates analytic p i)).rangeRestrict σ) v = v := by
  apply (actual_closed_layer_fixed_iff analytic p i k v).mp
  have old := (actual_closed_layer_fixed_iff analytic p i h v).mpr fixed
  intro x hx
  apply old x
  exact closure_mono (show
    (Subgroup.derivedSeries (actualImage analytic p i) k : Set (actualImage analytic p i)) ⊆
    (Subgroup.derivedSeries (actualImage analytic p i) h : Set (actualImage analytic p i))
    from Subgroup.derivedSeries_antitone (actualImage analytic p i) hk) hx

end Q473Plus.Exact
