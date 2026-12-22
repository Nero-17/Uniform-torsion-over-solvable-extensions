import Q473Plus.Effect.EqPatch
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K L Γ : Type} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {l : ℕ}

def oneEquation : Poly := [([],[((1:ℤ),1)])]

theorem one_eval (β : L) (xs : List L) : eval β xs oneEquation = 1 := by
  simp [oneEquation,eval,value]

theorem one_no_contact (v : Valuation L Γ) (r : K →+* L) (u : Fin l → L) :
    ¬ ∃ a : L, ((∀ i, v (a * r ((1 : MvPolynomial (Fin l) K).coeff i)) ≤ 1) ∧
      ∃ i, v (a * r ((1 : MvPolynomial (Fin l) K).coeff i)) = 1) ∧
      v (a * (1 : MvPolynomial (Fin l) K).eval₂ r u) < 1 := by
  rintro ⟨a,⟨_,i,hi⟩,lt⟩
  simp only [eval₂_one,mul_one] at lt
  by_cases h : i = 0
  · subst i
    simp at hi
    exact lt.ne hi
  · simp [coeff_one,h,Ne.symm h] at hi

theorem no_count {W : Type} (hit : W → Prop) [DecidablePred hit]
    (empty : ∀ w, ¬ hit w) (N : W → ℕ) (d : ℕ) :
    (∑ᶠ w, if hit w then Real.log (N w) else 0) / d = 0 := by
  simp [empty]
end Q473Plus.Effect.Payload
