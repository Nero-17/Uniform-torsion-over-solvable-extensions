import Cover24
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S X : Scheme.{0}} [IsAffine S] {I : Type}

noncomputable def ambient_eval28 (S : Scheme.{0}) [IsAffine S] (j : I) :
    MvPolynomial {k : I // k ≠ j} Γ(S, ⊤) →+* Γ(S ⨯ projective I, (standard_open09 S j).1) :=
  MvPolynomial.eval₂Hom
    ((prod.fst : S ⨯ projective I ⟶ S).appLE ⊤ (standard_open09 S j).1 (by simp)).hom
    (fun k => linear07_coord S j k.val)

variable (i : X ⟶ S ⨯ projective I) [IsClosedImmersion i] (j : I)

set_option backward.isDefEq.respectTransparency false in
theorem chart_factor28 :
    (chart_eval24 i j).comp
      (MvPolynomial.rename (Subtype.val : {k : I // k ≠ j} → I)).toRingHom =
    (i.app (standard_open09 S j).1).hom.comp (ambient_eval28 S j) := by
  ext x
  · simp [chart_eval24_C, chart_coeff24, ambient_eval28]
  · simp [chart_eval24_X, ambient_eval28]

theorem ambient_surj28
    (inverse : Γ(S ⨯ projective I, (standard_open09 S j).1) →
      MvPolynomial {k : I // k ≠ j} Γ(S, ⊤))
    (hinverse : Function.RightInverse inverse (ambient_eval28 S j)) :
    Function.Surjective (ambient_eval28 S j) :=
  hinverse.surjective

end Cartier473
