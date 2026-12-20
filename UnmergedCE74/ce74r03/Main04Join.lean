import Main04Next

namespace Q473Plus.Exact
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473.Variety Q473.Fields

/-- Equality of the pointwise fixed subspaces inside the same rational
coordinate space. Neither side assumes a chosen invariant complement. -/
theorem actual_closed_layer_fixed_subspace {g d : ℕ}
    (analytic : GeometricUniformisation) (p : ℕ) [Fact p.Prime]
    (i : Member g d) (h : ℕ) :
    (⨅ x ∈ closure (Subgroup.derivedSeries (actualImage analytic p i) h :
        Set (actualImage analytic p i)),
      LinearMap.ker (rationalAction (actualImage analytic p i) x - LinearMap.id)) =
    (⨅ σ ∈ ((solvableLayer i.K h).fixingSubgroup :
        Set (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)),
      LinearMap.ker (rationalAction (actualImage analytic p i)
        ((LayerCoordinates.representation (Gal i.K)
          (actualCoordinates analytic p i)).rangeRestrict σ) - LinearMap.id)) := by
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  exact actual_closed_layer_fixed_iff analytic p i h v

end Q473Plus.Exact
