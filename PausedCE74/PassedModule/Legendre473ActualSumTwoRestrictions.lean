import Legendre473ActualSumGlobal

namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

theorem sum_two_restrictions {S : Scheme} {T U V X D : Over S}
    (i : U ⟶ X) (j : V ⟶ X) (a : T ⟶ U) (b : T ⟶ V)
    (h : a ≫ i = b ≫ j) (s : X ⟶ D) (f : U ⟶ D) (g : V ⟶ D)
    (hf : i ≫ s = f) (hg : j ≫ s = g) :
    pullback.fst i j ≫ f = pullback.snd i j ≫ g ∧
    a ≫ f = (a ≫ i) ≫ s ∧ b ≫ g = (a ≫ i) ≫ s := by
  subst f
  subst g
  refine ⟨?_, (Category.assoc a i s).symm, ?_⟩
  · rw [← Category.assoc, pullback.condition, Category.assoc]
  · rw [← Category.assoc, h]

open scoped Classical
open Q473Plus.Lie
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem actual_sum_two_restrictions
    (f : sumPairOpen →ₐ[ℚ] K)
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    {U V X : Over (Spec (CommRingCat.of ℚ))}
    (i : U ⟶ X) (j : V ⟶ X)
    (a : fieldSource K ⟶ U) (b : fieldSource K ⟶ V)
    (h : a ≫ i = b ≫ j) (l r s : X ⟶ fieldTarget)
    (localSum : V ⟶ fieldTarget) (hj : j ≫ s = localSum)
    (hl : a ≫ i ≫ l = fieldChart (f.comp left))
    (hr : a ≫ i ≫ r = fieldChart (f.comp right))
    (hs : b ≫ localSum = fieldChart (f.comp sumPairEval))
    (hglobal : prod.lift l r ≫ plus = s) :
    let p := finiteEquiv K (f.comp left)
    let q := finiteEquiv K (f.comp right)
    prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
      fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some p) + pointEquiv K (some q))) := by
  have ev := (sum_two_restrictions i j a b h s (i ≫ s) localSum rfl hj).2.2
  exact actual_sum_global f plus (a ≫ i) l r s
    ((Category.assoc a i l).trans hl) ((Category.assoc a i r).trans hr)
    (ev.symm.trans hs) hglobal

end Q473.Legendre473.SumOverlap
