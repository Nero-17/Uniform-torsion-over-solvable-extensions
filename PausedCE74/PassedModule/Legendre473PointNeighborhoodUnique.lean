import Legendre473PairHitsUnique

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem unique_actual_addition_of_point_neighborhoods
    (charts : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (z : (fieldSource L).left),
      ∃ U : pairOpenSource.left.Opens,
        (prod.lift (fieldPoint p) (fieldPoint q)).left z ∈ U ∧
        ∃ f : U.toScheme ⟶ fieldTarget.left,
          f ≫ fieldTarget.hom = U.ι ≫ pairOpenSource.hom ∧
          ∀ (M : Type) [Field M] [Algebra ℚ M] [CharZero M]
            (v w : Option (FinitePoint M)) (a : (fieldSource M).left ⟶ U.toScheme),
            a ≫ U.ι = (prod.lift (fieldPoint v) (fieldPoint w)).left →
            a ≫ f =
              (fieldPoint ((pointEquiv M).symm (pointEquiv M v + pointEquiv M w))).left) :
    ∃! plus : pairOpenSource ⟶ fieldTarget, ActualPairAddition plus := by
  let U : {V : pairOpenSource.left.Opens // addition_chart_value V} →
      pairOpenSource.left.Opens := Subtype.val
  refine unique_addition_from_pair_hits U ?_ (fun i => i.property)
  intro L inst alg char p q
  let z : (fieldSource L).left := IsLocalRing.closedPoint L
  obtain ⟨V, hv, hval⟩ := charts L p q z
  exact ⟨⟨V, hval⟩, z, hv⟩

end Q473.Legendre473
