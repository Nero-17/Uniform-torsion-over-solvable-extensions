import Legendre473AdditionImageAtlas
import Legendre473PairHitsUnique
noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem uniqueAdditionFromFieldLifts473 {ι : Type} (X : ι → Scheme.{0})
    (j : ∀ i, X i ⟶ pairOpenSource.left) [∀ i, IsOpenImmersion (j i)]
    (s : ∀ i, X i ⟶ fieldTarget.left)
    (lifts : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)), ∃ i, ∃ a : (fieldSource L).left ⟶ X i,
        a ≫ j i = (prod.lift (fieldPoint p) (fieldPoint q)).left)
    (base : ∀ i, s i ≫ fieldTarget.hom = j i ≫ pairOpenSource.hom)
    (eval : ∀ i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ X i),
      a ≫ j i = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ s i = (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃! plus : pairOpenSource ⟶ fieldTarget, ActualPairAddition plus := by
  refine unique_addition_from_pair_hits (fun i => (j i).opensRange) ?_
    (fun i => additionImageChart473 (j i) (s i) (base i) (eval i))
  intro L _ _ _ p q
  obtain ⟨i,a,ha⟩ := lifts L p q
  let z : (fieldSource L).left := IsLocalRing.closedPoint L
  refine ⟨i,z,?_⟩
  rw [← ha]
  change (a ≫ j i) z ∈ Set.range (j i)
  exact ⟨a z,rfl⟩

end Q473.Legendre473
