import Cover28
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S X : Scheme.{0}} [IsAffine S] {I : Type}
    (i : X ⟶ S ⨯ projective I) [IsClosedImmersion i] (j : I)

set_option backward.isDefEq.respectTransparency false in
theorem chart_surj30 (ambient : Function.Surjective (ambient_eval28 S j)) :
    Function.Surjective (chart_eval24 i j) := by
  intro s
  obtain ⟨t, ht⟩ := cover06_surjective i (standard_open09 S j) s
  obtain ⟨p, hp⟩ := ambient t
  refine ⟨MvPolynomial.rename (Subtype.val : {k : I // k ≠ j} → I) p, ?_⟩
  have e := DFunLike.congr_fun (chart_factor28 i j) p
  rw [RingHom.comp_apply, RingHom.comp_apply, hp, ht] at e
  exact e

theorem chart_surj30_of_inverse
    (inverse : Γ(S ⨯ projective I, (standard_open09 S j).1) →
      MvPolynomial {k : I // k ≠ j} Γ(S, ⊤))
    (hinverse : Function.RightInverse inverse (ambient_eval28 S j)) :
    Function.Surjective (chart_eval24 i j) :=
  chart_surj30 i j (ambient_surj28 j inverse hinverse)

end Cartier473
