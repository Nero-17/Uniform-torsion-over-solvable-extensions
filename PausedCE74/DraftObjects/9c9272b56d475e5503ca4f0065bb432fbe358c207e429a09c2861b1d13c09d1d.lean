import Cover24

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload

namespace Cartier473

variable {S X : Scheme.{0}} [IsAffine S] {I : Type}
    (i : X ⟶ S ⨯ projective I) [IsClosedImmersion i]
    (j : I) (V : X.Opens) (h : V ≤ (cover06 i (standard_open09 S j)).1)

noncomputable def chart_restrict26 :
    MvPolynomial I Γ(S, ⊤) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom.comp (chart_eval24 i j)

set_option backward.isDefEq.respectTransparency false in
theorem chart_restrict26_X (k : I) :
    chart_restrict26 i j V h (MvPolynomial.X k) =
      (i.appLE (standard_open09 S j).1 V h).hom (linear07_coord S j k) := by
  rw [chart_restrict26, RingHom.comp_apply, chart_eval24_X]
  rfl

theorem chart_restrict26_linear (F : Finset I) (a : I → Γ(S, ⊤)) :
    chart_restrict26 i j V h (∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k) =
      ∑ k ∈ F, (X.presheaf.map (homOfLE h).op).hom (chart_coeff24 i j (a k)) *
        (i.appLE (standard_open09 S j).1 V h).hom (linear07_coord S j k) := by
  simp only [map_sum, map_mul, chart_restrict26_X]
  simp only [chart_restrict26, RingHom.comp_apply, chart_eval24_C]

end Cartier473
