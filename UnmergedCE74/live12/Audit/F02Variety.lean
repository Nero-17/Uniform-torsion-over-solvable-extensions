import Legendre473PairRefinedAssembly

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem f02_refined_variety
    (charts : Bool × Bool → pairOpenSource.left.Opens)
    (cover : (⨆ b, charts b) = ⊤)
    (I : Bool × Bool → Type)
    (U : ∀ b, I b → pairOpenSource.left.Opens)
    (refineCover : ∀ b, charts b ≤ ⨆ i, U b i)
    (f : ∀ b i, Over.mk ((U b i).ι ≫ pairOpenSource.hom) ⟶ fieldTarget)
    (eval : ∀ b i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ (U b i).toScheme),
      a ≫ (U b i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ (f b i).left =
        (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃ plus : pairOpenSource ⟶ fieldTarget, ∃ ha : ActualPairAddition plus,
      (∀ b i, (U b i).ι ≫ plus.left = (f b i).left) ∧
      (actualPairVariety plus ha).obj = legendreObject ∧
      (actualPairVariety plus ha).dim = 1 ∧
      GeometricallyConnected (actualPairVariety plus ha).obj.hom := by
  obtain ⟨plus, ⟨hr, ha⟩, _⟩ := pair_refined_assembly charts cover I U refineCover f eval
  exact ⟨plus, ha, hr, actualPairVariety_obj plus ha, actualPairVariety_dim plus ha, (actualPairVariety plus ha).connected⟩
end Q473.Legendre473
