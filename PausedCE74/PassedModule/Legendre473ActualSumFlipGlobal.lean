import Legendre473ActualSumGlobal
import Legendre473TranslatedFixed

namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Lie
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem actual_sum_flip_none (p : FinitePoint K) :
    (pointEquiv K).symm
      (pointEquiv K (some p) + pointEquiv K (some (FinitePoint.flip p))) = none := by
  apply (pointEquiv K).injective
  rw [Equiv.apply_symm_apply, actual_point_flip K p, add_neg_cancel]
  rfl

theorem actual_sum_global_none_iff
    (f : sumPairOpen →ₐ[ℚ] K)
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    {T : Over (Spec (CommRingCat.of ℚ))}
    (u : fieldSource K ⟶ T) (l r s : T ⟶ fieldTarget)
    (hl : u ≫ l = fieldChart (f.comp left))
    (hr : u ≫ r = fieldChart (f.comp right))
    (hs : u ≫ s = fieldChart (f.comp sumPairEval))
    (hglobal : prod.lift l r ≫ plus = s) :
    let p := finiteEquiv K (f.comp left)
    let q := finiteEquiv K (f.comp right)
    prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
      fieldPoint (none : Option (FinitePoint K)) ↔ q = FinitePoint.flip p := by
  dsimp only
  have h := actual_sum_global f plus u l r s hl hr hs hglobal
  dsimp only at h
  rw [h]
  constructor
  · intro he
    have he' :
      (pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K (f.comp left))) +
         pointEquiv K (some (finiteEquiv K (f.comp right))))
      = none := (fieldPointEquiv K).injective he
    have hz := congrArg (pointEquiv K) he'
    rw [Equiv.apply_symm_apply] at hz
    apply Option.some.inj
    apply (pointEquiv K).injective
    rw [actual_point_flip]
    exact eq_neg_of_add_eq_zero_right hz
  · intro he
    rw [he, actual_sum_flip_none]

end Q473.Legendre473.SumOverlap