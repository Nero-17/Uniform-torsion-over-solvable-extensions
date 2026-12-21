import Legendre473CubicFieldOutput
import Legendre473MixedLocalDecode
import Legendre473LawExt

namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial MixedOrigin
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem cubic_mixed_chart_output (p q : FinitePoint K)
    (hd : cubicDifference p.val.1 q.val.1 ≠ 0)
    (hn : 1+(4-p.val.1-q.val.1)*
      ((p.val.2+q.val.2)*(cubicDifference p.val.1 q.val.1)⁻¹)^2 ≠ 0)
    (f : Chart true →ₐ[ℚ] K) (t : K) (ht : (1-p.val.1*f (x true))*t = 1)
    (k : f (y true)^2 = f (x true)*(1-f (x true))*(1-3*f (x true)))
    (same : fieldPoint (some q) = fieldPoint (infinityPoint (f (x true)) (f (y true)) k)) :
    ∃ r : Chart true →ₐ[ℚ] K, ∃ H : aeval ![mixedX p.val.1 p.val.2 (f (x true)) (f (y true)) t,
      mixedY p.val.1 p.val.2 (f (x true)) (f (y true)) t] (equation false) = 0,
      fieldChart r = fieldChart (chartEval false _ _ H) := by
  obtain ⟨r, hr⟩ := cubic_field_output p q hd hn
  obtain ⟨H, hm⟩ := mixedLocalDecode p f t ht k
  refine ⟨r, H, ?_⟩
  apply (fieldPointEquiv K).symm.injective
  apply (pointEquiv K).injective
  have e : some q = infinityPoint (f (x true)) (f (y true)) k := (fieldPointEquiv K).injective same
  rw [hr, hm, e]

theorem cubic_mixed_reduced_overlap
    {C M : Over (Spec (.of ℚ))} (c : C ⟶ fieldTarget ⨯ fieldTarget)
    (m : M ⟶ fieldTarget ⨯ fieldTarget) (sc : C ⟶ fieldTarget) (sm : M ⟶ fieldTarget)
    [AlgebraicGeometry.IsReduced (pullback c m).left] [IsSeparated fieldTarget.hom]
    (eval : ∀ (L : Type) [Field L] (s : Spec (.of L) ⟶ Spec (.of ℚ))
      (a : Over.mk s ⟶ C) (b : Over.mk s ⟶ M),
      a ≫ c ≫ prod.fst = b ≫ m ≫ prod.fst →
      a ≫ c ≫ prod.snd = b ≫ m ≫ prod.snd → a ≫ sc = b ≫ sm) :
    pullback.fst c m ≫ sc = pullback.snd c m ≫ sm := by
  apply Q473.Variety.Law.ext_reduced
  intro L inst s w
  have he : (w ≫ pullback.fst c m) ≫ c = (w ≫ pullback.snd c m) ≫ m := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  rw [← Category.assoc, ← Category.assoc]
  apply eval L s (w ≫ pullback.fst c m) (w ≫ pullback.snd c m)
  · rw [← Category.assoc, he, Category.assoc]
  · rw [← Category.assoc, he, Category.assoc]
end Q473.Legendre473