import Cover09
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S X : Scheme.{0}} [IsAffine S] {I : Type}
    (i : X ⟶ S ⨯ projective I) [IsClosedImmersion i]

noncomputable def chart_coeff24 (j : I) :
    Γ(S, ⊤) →+* Γ(X, i ⁻¹ᵁ (standard_open09 S j).1) :=
  (i.app (standard_open09 S j).1).hom.comp
    ((prod.fst : S ⨯ projective I ⟶ S).appLE ⊤ (standard_open09 S j).1 (by simp)).hom

noncomputable def chart_eval24 (j : I) :
    MvPolynomial I Γ(S, ⊤) →+* Γ(X, i ⁻¹ᵁ (standard_open09 S j).1) :=
  MvPolynomial.eval₂Hom (chart_coeff24 i j)
    (fun k => (i.app (standard_open09 S j).1).hom (linear07_coord S j k))

theorem chart_eval24_X (j k : I) :
    chart_eval24 i j (MvPolynomial.X k) =
      (i.app (standard_open09 S j).1).hom (linear07_coord S j k) := by
  unfold chart_eval24
  first | exact MvPolynomial.eval₂Hom_X _ _ _ | exact MvPolynomial.eval₂Hom_C _ _ _

theorem chart_eval24_C (j : I) (a : Γ(S, ⊤)) :
    chart_eval24 i j (MvPolynomial.C a) = chart_coeff24 i j a := by
  unfold chart_eval24
  first | exact MvPolynomial.eval₂Hom_X _ _ _ | exact MvPolynomial.eval₂Hom_C _ _ _

theorem chart_eval24_linear (j : I) (F : Finset I) (a : I → Γ(S, ⊤)) :
    chart_eval24 i j (∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k) =
      ∑ k ∈ F, chart_coeff24 i j (a k) *
        (i.app (standard_open09 S j).1).hom (linear07_coord S j k) := by
  simp only [map_sum, map_mul, chart_eval24_C, chart_eval24_X]
end Cartier473

