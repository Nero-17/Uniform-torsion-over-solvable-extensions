import Legendre473PointNeighborhoodGlue

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem additionImageChart473 {X : Scheme.{0}} (j : X ⟶ pairOpenSource.left)
    [IsOpenImmersion j] (s : X ⟶ fieldTarget.left)
    (hs : s ≫ fieldTarget.hom = j ≫ pairOpenSource.hom)
    (eval : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ X),
      a ≫ j = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ s = (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    addition_chart_value j.opensRange := by
  have hr : Set.range j.opensRange.ι ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  let k := IsOpenImmersion.lift j j.opensRange.ι hr
  have hk : k ≫ j = j.opensRange.ι := IsOpenImmersion.lift_fac j j.opensRange.ι hr
  refine ⟨k ≫ s, ?_, ?_⟩
  · rw [Category.assoc, hs, ← Category.assoc, hk]
  · intro L _ _ _ p q a ha
    rw [← Category.assoc]
    exact eval L p q (a ≫ k) (by rw [Category.assoc, hk, ha])

theorem uniqueAdditionImageAtlas473 {ι : Type} (X : ι → Scheme.{0})
    (j : ∀ i, X i ⟶ pairOpenSource.left) [∀ i, IsOpenImmersion (j i)]
    (s : ∀ i, X i ⟶ fieldTarget.left)
    (cover : ∀ x : pairOpenSource.left, ∃ i, ∃ y : X i, j i y = x)
    (base : ∀ i, s i ≫ fieldTarget.hom = j i ≫ pairOpenSource.hom)
    (eval : ∀ i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ X i),
      a ≫ j i = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ s i = (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃! plus : pairOpenSource ⟶ fieldTarget, ActualPairAddition plus := by
  apply unique_addition_from_neighborhoods
  intro x
  obtain ⟨i,y,hy⟩ := cover x
  refine ⟨(j i).opensRange, ?_, additionImageChart473 (j i) (s i) (base i) (eval i)⟩
  change x ∈ Set.range (j i)
  exact ⟨y,hy⟩

end Q473.Legendre473
