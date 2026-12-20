import ExactStable453
import Q473Plus.Exact.ActualImage
namespace Q473Plus.Exact
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473.Variety Q473.Fields

theorem actual_closed_derived_image {g d : ℕ} (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] (i : Member g d) (h : ℕ) :
    (LayerCoordinates.representation (Gal i.K) (actualCoordinates analytic p i)).rangeRestrict ''
      ((solvableLayer i.K h).fixingSubgroup : Set (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)) =
        closure (Subgroup.derivedSeries (actualImage analytic p i) h :
          Set (actualImage analytic p i)) := by
  letI : CompactSpace (Gal i.K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K))
  have ct := LayerCoordinates.continuous_representation (Gal i.K) (actualCoordinates analytic p i)
    (hgroup := inferInstanceAs (IsTopologicalGroup (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)))
    (fun x => i.variety.point_stabilizer_isOpen x)
  rw [layer_fixingSubgroup_eq]
  exact ExactStable453.closed_derived_image
    (LayerCoordinates.representation (Gal i.K) (actualCoordinates analytic p i)).rangeRestrict
    (ct.subtype_mk _) (MonoidHom.rangeRestrict_surjective _) h

#print axioms actual_closed_derived_image
#print axioms ExactStable453.fixed_layer
end Q473Plus.Exact


