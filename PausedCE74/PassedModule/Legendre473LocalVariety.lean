import Legendre473PairLocalOnly

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem legendre_variety_of_local_maps {ι : Type} (U : ι → pairOpenSource.left.Opens)
    (hU : (⨆ i, U i) = ⊤)
    (f : ∀ i, Over.mk ((U i).ι ≫ pairOpenSource.hom) ⟶ fieldTarget)
    (eval : ∀ i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ (U i).toScheme),
      a ≫ (U i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ (f i).left =
        (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃ (plus : pairOpenSource ⟶ fieldTarget) (ha : ActualPairAddition plus),
      (∀ i, (U i).ι ≫ plus.left = (f i).left) ∧
      (actualPairVariety plus ha).obj = legendreObject ∧
      (actualPairVariety plus ha).dim = 1 ∧
      GeometricallyConnected (actualPairVariety plus ha).obj.hom ∧
      ∀ (T : Over (Spec (.of ℚ))) (x y : T ⟶ legendreObject),
        letI : AddCommGroup (T ⟶ legendreObject) := (actualPairVariety plus ha).groupLaw T
        (x + y : T ⟶ legendreObject) = prod.lift x y ≫ plus := by
  obtain ⟨plus, ⟨hr, ha⟩, _⟩ := pair_local_only U hU f eval
  exact ⟨plus, ha, hr, actualPairVariety_obj plus ha, actualPairVariety_dim plus ha,
    (actualPairVariety plus ha).connected, fun _ _ _ => rfl⟩

end Q473.Legendre473
