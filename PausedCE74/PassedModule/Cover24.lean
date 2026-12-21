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

private theorem eval_variable75 {R T σ : Type*} [CommRing R] [CommRing T]
    (c : R →+* T) (v : σ → T) (k : σ) :
    MvPolynomial.eval₂Hom c v (MvPolynomial.X k) = v k := by
  change MvPolynomial.eval₂ c v (MvPolynomial.X k) = v k
  rw [MvPolynomial.eval₂_X]

set_option backward.isDefEq.respectTransparency false in
theorem chart_eval24_X (j k : I) :
    chart_eval24 i j (MvPolynomial.X k) =
      (i.app (standard_open09 S j).1).hom (linear07_coord S j k) := by
  exact eval_variable75 (chart_coeff24 i j)
    (fun t : I => (i.app (standard_open09 S j).1).hom
      (show Γ(S ⨯ projective I, (standard_open09 S j).1) from linear07_coord S j t)) k

theorem chart_eval24_C (j : I) (a : Γ(S, ⊤)) :
    chart_eval24 i j (MvPolynomial.C a) = chart_coeff24 i j a := by
  unfold chart_eval24
  rw [MvPolynomial.eval₂Hom_C]

theorem chart_eval24_linear (j : I) (F : Finset I) (a : I → Γ(S, ⊤)) :
    chart_eval24 i j (∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k) =
      ∑ k ∈ F, chart_coeff24 i j (a k) *
        (i.app (standard_open09 S j).1).hom (linear07_coord S j k) := by
  simp only [map_sum, map_mul, chart_eval24_C, chart_eval24_X]
end Cartier473

