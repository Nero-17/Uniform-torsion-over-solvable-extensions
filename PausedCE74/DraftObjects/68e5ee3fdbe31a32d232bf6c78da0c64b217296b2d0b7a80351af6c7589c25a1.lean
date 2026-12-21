import Legendre473ActualPlusUnique
import Legendre473PairOpenLift

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- Local formulas give existence. Uniqueness is independent of the
cover and only requires agreement with addition on field points. -/
theorem pair_open_global_unique {ι : Type} (U : ι → pairOpenSource.left.Opens)
    (hU : (⨆ i, U i) = ⊤)
    (f : ∀ i, Over.mk ((U i).ι ≫ pairOpenSource.hom) ⟶ fieldTarget)
    (hf : ∀ i j, pullback.fst (U i).ι (U j).ι ≫ (f i).left =
      pullback.snd (U i).ι (U j).ι ≫ (f j).left)
    (eval : ∀ i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ (U i).toScheme),
      a ≫ (U i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ (f i).left =
        (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃! plus : pairOpenSource ⟶ fieldTarget, ActualPairAddition plus := by
  obtain ⟨plus, ⟨_, law⟩, _⟩ := pair_open_glue_local U hU f hf eval
  exact ⟨plus, law, fun other ho => actualPlusUnique other plus ho law⟩

end Q473.Legendre473
end
