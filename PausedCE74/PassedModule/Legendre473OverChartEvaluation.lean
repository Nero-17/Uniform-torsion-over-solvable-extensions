import Legendre473LocalPairFieldMorphism

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev chartPair473 := fieldTarget ⨯ fieldTarget

theorem chart_pair_over_lift {L : Type} [Field L] [Algebra ℚ L] [CharZero L]
    (p q : Option (FinitePoint L)) (U : chartPair473.left.Opens)
    (a : (fieldSource L).left ⟶ U.toScheme)
    (ha : a ≫ U.ι = (prod.lift (fieldPoint p) (fieldPoint q)).left) :
    ∃ b : fieldSource L ⟶ Over.mk (U.ι ≫ chartPair473.hom), b.left = a := by
  have hw : a ≫ U.ι ≫ chartPair473.hom = (fieldSource L).hom := by
    rw [← Category.assoc, ha]
    exact Over.w (prod.lift (fieldPoint p) (fieldPoint q))
  exact ⟨Over.homMk a hw, rfl⟩

theorem chart_pair_over_evaluation {ι : Type} (U : ι → chartPair473.left.Opens)
    (hU : (⨆ i, U i) = ⊤)
    (f : ∀ i, Over.mk ((U i).ι ≫ chartPair473.hom) ⟶ fieldTarget)
    (eval : ∀ i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L))
      (b : fieldSource L ⟶ Over.mk ((U i).ι ≫ chartPair473.hom)),
      b.left ≫ (U i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      b ≫ f i = fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))) :
    ∃ plus : chartPair473 ⟶ fieldTarget,
      (∀ i, (U i).ι ≫ plus.left = (f i).left) ∧
      ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L] (p q : Option (FinitePoint L)),
        prod.lift (fieldPoint p) (fieldPoint q) ≫ plus =
          fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q)) := by
  apply local_pair_field_morphism U hU f
  intro i L inst alg char p q a ha
  obtain ⟨b, hb⟩ := chart_pair_over_lift p q (U i) a ha
  subst a
  exact congrArg (fun t : fieldSource L ⟶ fieldTarget => t.left) (eval i L p q b ha)

end Q473.Legendre473
