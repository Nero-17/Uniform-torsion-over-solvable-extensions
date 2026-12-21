import Mathlib
namespace Q473Plus.Effect.Payload
open MvPolynomial

theorem polarQuotientSpan310 {M : Type} [Field M] {a n : ℕ}
    (I : Ideal (MvPolynomial (Fin a) M))
    (v : Fin n → (MvPolynomial (Fin a) M ⧸ I))
    (one : 1 ∈ Submodule.span M (Set.range v))
    (stable : ∀ x ∈ Submodule.span M (Set.range v), ∀ j,
      x * Ideal.Quotient.mk I (X j) ∈ Submodule.span M (Set.range v)) :
    FiniteDimensional M (MvPolynomial (Fin a) M ⧸ I) := by
  let S := Submodule.span M (Set.range v)
  let q := Ideal.Quotient.mkₐ M I
  have each (p : MvPolynomial (Fin a) M) : q p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : (C c : MvPolynomial (Fin a) M) = c • (1 : MvPolynomial (Fin a) M) := by
        rw [Algebra.smul_def, mul_one] <;> rfl
      rw [hc, map_smul, map_one]
      exact S.smul_mem c one
    | add p r hp hr =>
      rw [map_add]
      exact S.add_mem hp hr
    | mul_X p i hp =>
      rw [map_mul]
      exact stable _ hp i
  have top : S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact each p
  have fg : S.FG := Submodule.fg_span (Set.finite_range v)
  rw [top] at fg
  exact ⟨fg⟩

#print axioms polarQuotientSpan310
end Q473Plus.Effect.Payload
