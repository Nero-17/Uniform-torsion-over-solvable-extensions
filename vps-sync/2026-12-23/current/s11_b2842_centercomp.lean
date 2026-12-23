import Mathlib

open CategoryTheory TopologicalSpace IsLocalRing

namespace AlgebraicGeometry.Q473Center

universe u

-- General local-ring form, in particular for a valuation subring of K(X)
-- with i its inclusion. No locality of i is required.
variable {X : Scheme.{u}} [IsIntegral X] {R : CommRingCat.{u}} [IsLocalRing R]
    (g : Spec R ⟶ X) (i : R ⟶ X.functionField)
    (hg : Spec.map i ≫ g = X.fromSpecStalk (genericPoint X))

include hg in
theorem center_comp :
    Scheme.stalkClosedPointTo g ≫ i =
      X.presheaf.stalkSpecializes
        (show genericPoint X ⤳ g (closedPoint R) from
          (genericPoint_spec X).specializes trivial) := by
  apply Spec.map_injective
  rw [← cancel_mono (X.fromSpecStalk (g (closedPoint R)))]
  simpa only [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk] using hg

include hg in
theorem center_germ {U : X.Opens} [Nonempty U] (hx : g (closedPoint R) ∈ U)
    (f : Γ(X, U)) :
    i (Scheme.stalkClosedPointTo g (X.presheaf.germ U _ hx f)) =
      X.germToFunctionField U f := by
  rw [← ConcreteCategory.comp_apply, center_comp g i hg,
      ← ConcreteCategory.comp_apply, X.presheaf.germ_stalkSpecializes]

end AlgebraicGeometry.Q473Center
