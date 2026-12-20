import Legendre473RefinedFieldMorphism
import Legendre473ActualPairVariety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000


theorem refined_actual_pair_addition
    (charts : Bool × Bool → refinedFieldSource.left.Opens)
    (cover : (⨆ b, charts b) = ⊤)
    (I : Bool × Bool → Type)
    (U : ∀ b, I b → refinedFieldSource.left.Opens)
    (refineCover : ∀ b, charts b ≤ ⨆ i, U b i)
    (f : ∀ b i, Over.mk ((U b i).ι ≫ refinedFieldSource.hom) ⟶ fieldTarget)
    (eval : ∀ b i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ (U b i).toScheme),
      a ≫ (U b i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ (f b i).left =
        (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃ plus : refinedFieldSource ⟶ fieldTarget,
      (∀ b i, (U b i).ι ≫ plus.left = (f b i).left) ∧
      ActualPairAddition plus := by
  obtain ⟨plus, hr, ha⟩ := refined_field_morphism charts cover I U refineCover f eval
  refine ⟨plus, hr, ?_⟩
  intro L inst alg char p q
  rw [ha L p q]
  let r := (pointEquiv L).symm (pointEquiv L p + pointEquiv L q)
  exact (congrArg (pointEquiv L) ((fieldPointEquiv L).symm_apply_apply r)).trans
    ((pointEquiv L).apply_symm_apply _)

end Q473.Legendre473
