import Legendre473PairLocalOnly

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem actual_addition_of_local_values {ι : Type}
    (U : ι → pairOpenSource.left.Opens) (hU : (⨆ i, U i) = ⊤)
    (charts : ∀ i, ∃ f : (U i).toScheme ⟶ fieldTarget.left,
      f ≫ fieldTarget.hom = (U i).ι ≫ pairOpenSource.hom ∧
      ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
        (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ (U i).toScheme),
        a ≫ (U i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
        a ≫ f =
          (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃ plus : pairOpenSource ⟶ fieldTarget, ActualPairAddition plus := by
  classical
  let f : ∀ i, Over.mk ((U i).ι ≫ pairOpenSource.hom) ⟶ fieldTarget :=
    fun i => Over.homMk (charts i).choose (charts i).choose_spec.1
  obtain ⟨plus, hplus, _⟩ := pair_local_only U hU f (by
    intro i L _ _ _ p q a ha
    exact (charts i).choose_spec.2 L p q a ha)
  exact ⟨plus, hplus.2⟩

end Q473.Legendre473