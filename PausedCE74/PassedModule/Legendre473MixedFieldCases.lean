import Legendre473MixedNonzeroEval

noncomputable section
namespace Q473.Legendre473.MixedOrigin
open MvPolynomial

theorem mixedFieldCases {K : Type} [Field K] [Algebra ℚ K]
    (p : FinitePoint K) (f : Chart true →ₐ[ℚ] K) (t : K)
    (ht : (1-p.val.1*f (x true))*t = 1)
    (k : f (y true)^2 = f (x true)*(1-f (x true))*(1-3*f (x true))) :
    let a := p.val.1
    let b := p.val.2
    let u := f (x true)
    let v := f (y true)
    ∃ H : aeval ![mixedX a b u v t, mixedY a b u v t] (equation false) = 0,
      ∃ q : FinitePoint K,
        fieldChart (chartEval false _ _ H) = fieldPoint (some q) ∧
        ((u = 0 ∧ q = p) ∨
         (u ≠ 0 ∧ 1/u-a ≠ 0 ∧
          q.val.1 = ((v/u^2-b)/(1/u-a))^2 + 4-a-1/u ∧
          q.val.2 = ((v/u^2-b)/(1/u-a))*(a-q.val.1)-b)) := by
  intro a b u v
  by_cases hu : f (x true) = 0
  · obtain ⟨H, e⟩ := actualMixedOrigin p f hu t ht
    exact ⟨H, p, e, Or.inl ⟨hu, rfl⟩⟩
  · obtain ⟨hd,H,q,e,eqs⟩ := mixedNonzeroEval a b u v t hu ht (by change p.val.2^2 = p.val.1*(p.val.1-1)*(p.val.1-3); rw [p.property]; ring) k
    exact ⟨H,q,e,Or.inr ⟨hu,hd,eqs⟩⟩

end Q473.Legendre473.MixedOrigin

