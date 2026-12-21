import Legendre473ActualSumComplete

namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem sum_pair_restrict {S : Scheme} {T U D : Over S}
    (u : U ⟶ T) (l r : T ⟶ D) (plus : D ⨯ D ⟶ D) :
    prod.lift (u ≫ l) (u ≫ r) ≫ plus = u ≫ prod.lift l r ≫ plus := by
  have hp : prod.lift (u ≫ l) (u ≫ r) = u ≫ prod.lift l r := by
    apply prod.hom_ext <;> simp
  rw [hp, Category.assoc]

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem actual_sum_global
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
      fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some p) + pointEquiv K (some q))) := by
  apply actual_sum_complete f plus
  rw [← hl, ← hr, ← hs, sum_pair_restrict, hglobal]

end Q473.Legendre473.SumOverlap
