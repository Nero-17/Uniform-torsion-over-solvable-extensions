import Q473Plus.Effect.SpanTest
import Q473Plus.Effect.Rotate
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {l r : ℕ}

theorem spanTest_normalized (c : R → k) (one : R) (hc : c one = 1)
    (a : Fin l → Formula (R ⊕ I) (Fin r)) (x : I → Ω)
    (hom : ∀ i, ∃ d, ((a i).poly (familyCoeff c x)).IsHomogeneous d)
    (pass : holds c (spanTest one a) x) :
    ∀ h : Fin r → Ω, h ≠ 0 → ∃ j : Fin r, ∃ y : Fin r → Ω,
      (∀ i, aeval y ((normalizedEquations (.inl one) a j i).poly (familyCoeff c x)) = 0) ∧
      ∑ i, h i * y i ≠ 0 := by
  intro h hn
  obtain ⟨u,hu,ne⟩ := (spanTest_spec c one a x).mp pass h hn
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! z
    exact ne (by simp [z])
  refine ⟨j,fun i => u i / u j,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp [normalizedEquations,Formula.poly,familyCoeff,hc,hj]
    | succ t =>
      simp only [normalizedEquations,Fin.cons_succ]
      obtain ⟨d,hd⟩ := hom t
      exact (Payload.homogeneous_ratio_zero (algebraMap Ω Ω) u j hj hd).mpr (hu t)
  · simp only [← mul_div_assoc,← Finset.sum_div]
    exact div_ne_zero ne hj
end Q473Plus.Effect.Atlas.Query
