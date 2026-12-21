import Legendre473MixedFieldCases
import Legendre473ActualSumGlobal

noncomputable section
namespace Q473.Legendre473.MixedOrigin
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K]

theorem mixedInfinityRelation (f : Chart true →ₐ[ℚ] K) :
    f (y true)^2 = f (x true)*(1-f (x true))*(1-3*f (x true)) := by
  have he := congrArg f (chart_equation true)
  unfold x y
  simp [equation] at he
  have hthree : f (chartQuot true 3) = (3 : K) := by
    rw [map_ofNat, map_ofNat]
  rw [hthree] at he
  exact sub_eq_zero.mp he

theorem mixedGlobalCases (p : FinitePoint K) (f : Chart true →ₐ[ℚ] K)
    (t : K) (ht : (1-p.val.1*f (x true))*t = 1)
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    {T : Over (Spec (CommRingCat.of ℚ))}
    (j : fieldSource K ⟶ T) (l r s : T ⟶ fieldTarget)
    (hl : j ≫ l = fieldPoint (some p)) (hr : j ≫ r = fieldChart f)
    (hglobal : prod.lift l r ≫ plus = s)
    (hs : ∀ H : aeval ![mixedX p.val.1 p.val.2 (f (x true)) (f (y true)) t,
        mixedY p.val.1 p.val.2 (f (x true)) (f (y true)) t] (equation false) = 0,
      j ≫ s = fieldChart (chartEval false _ _ H)) :
    let a := p.val.1
    let b := p.val.2
    let u := f (x true)
    let v := f (y true)
    ∃ q : FinitePoint K,
      prod.lift (fieldPoint (some p)) (fieldChart f) ≫ plus = fieldPoint (some q) ∧
      ((u = 0 ∧ fieldChart f = fieldPoint (K := K) none ∧ q = p) ∨
       (u ≠ 0 ∧ 1/u-a ≠ 0 ∧
        q.val.1 = ((v/u^2-b)/(1/u-a))^2 + 4-a-1/u ∧
        q.val.2 = ((v/u^2-b)/(1/u-a))*(a-q.val.1)-b)) := by
  intro a b u v
  obtain ⟨H, q, e, hc⟩ := mixedFieldCases p f t ht (mixedInfinityRelation f)
  refine ⟨q, ?_, ?_⟩
  · rw [← hl, ← hr, SumOverlap.sum_pair_restrict, hglobal, hs H, e]
  · rcases hc with ⟨hu, rfl⟩ | hn
    · refine Or.inl ⟨hu, ?_, rfl⟩
      rw [infinityEval_unique f hu]
      rfl
    · exact Or.inr hn

end Q473.Legendre473.MixedOrigin
